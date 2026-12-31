module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArrowBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Strictness through based maps -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open FundamentalCurve

variable {R S : Arith}

namespace Bundle

variable {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}
variable {X : R.C} {u : Mor X A.obj} {v : Mor X B.obj}

theorem Roof.square (hf : A.Roof B f u v)
    {i : Mor A.obj C.obj} {j : Mor B.obj D.obj}
    (sq : A.map C i ≫ₐ g = f ≫ₐ B.map D j) :
    C.Roof D g (u ≫ₐ i) (v ≫ₐ j) := by
  unfold Roof at *
  rw [← mapIn_seq_map, Mor.seq_assoc, sq, ← Mor.seq_assoc, hf, mapIn_seq_map]

theorem Rat.square_le (hf : A.Rat B f) (hg : C.Rat D g)
    {i : Mor A.obj C.obj} {j : Mor B.obj D.obj}
    (sq : A.map C i ≫ₐ g = f ≫ₐ B.map D j) :
    i.push (A.domain B f) ≤ C.domain D g ∧ j.push (A.im B f) ≤ C.im D g := by
  rw [← range_src,← range_tgt,← Mor.range_seq,← Mor.range_seq]
  exact ⟨hg.le_domain (hf.roof.square sq), hg.le_im (hf.roof.square sq)⟩

theorem Rat.square_eq (hf : A.Rat B f) (hg : C.Rat D g)
    (i : IsoA A.obj C.obj) (j : IsoA B.obj D.obj)
    (sq : A.map C i.hom ≫ₐ g = f ≫ₐ B.map D j.hom) :
    C.domain D g = i.hom.push (A.domain B f) ∧ C.im D g = j.hom.push (A.im B f) := by
  have sq' : C.map A i.inv ≫ₐ f = g ≫ₐ D.map B j.inv := by
    have eq := congrArg (fun z => C.map A i.inv ≫ₐ z ≫ₐ D.map B j.inv) sq.symm
    rw [Mor.seq_assoc f, map_seq_map,j.hom_inv,map_aid,Mor.seq_aid,
      Mor.seq_assoc (A.map ..), ← Mor.seq_assoc _ (A.map ..), map_seq_map,
      i.inv_hom,map_aid,Mor.aid_seq] at eq
    exact eq
  obtain ⟨a,b⟩ := hf.square_le hg sq
  obtain ⟨c,d⟩ := hg.square_le hf sq'
  refine ⟨le_antisymm ?_ a, le_antisymm ?_ b⟩
  · rw [IsoA.push_eq_pull,← Mor.push_le_iff]; exact c
  · rw [IsoA.push_eq_pull,← Mor.push_le_iff]; exact d

end Bundle

namespace BasedAddMap

variable {C : Ac} {F : AF C R.B} {G : AF C S.B} {X Y}
variable (m : BasedAddMap F G) (f : Mor (F.bundle X).gen (F.bundle Y).gen)

theorem im_arrow (hf : (F.bundle X).Rat (F.bundle Y) f) :
    (G.bundle X).im (G.bundle Y) (m.arrow f) = m.sub ((F.bundle X).im (F.bundle Y) f) := by
  rw [sub, ← m.im hf]
  exact ((m.rat hf).square_eq (m.rat_arrow f hf) (m.ciso X) (m.ciso Y) (m.giso_arrow f)).2

theorem sub_obj (p : Sb (F.bundle X).obj) :
    Nonempty (IsoA (m.sub p).obj (m.c p.obj)) := by
  refine ⟨(m.sub p).incl_monic.iso
    ((m.exactC.map_monic p.incl_monic).seq (m.ciso X).hom_monic) ?_⟩
  rw [Sb.range_incl, Mor.range_seq,sub]; rfl

theorem sub_quot (p : Sb (F.bundle X).obj) :
    Nonempty (IsoA (m.sub p).quot (m.c p.quot)) := by
  refine ⟨(m.sub p).proj_epic.iso
    ((m.ciso X).inv_epic.seq (m.exactC.map_epic p.proj_epic)) ?_⟩
  rw [Sb.ker_proj,Mor.ker_seq,sub,IsoA.push_eq_pull,← m.exactC.sub_ker,Sb.ker_proj]

theorem obs_arrow (hf : (F.bundle X).Rat (F.bundle Y) f)
    (r : R.C → ℝ) (s : S.C → ℝ)
    (hi : ∀ {X Y : S.C}, IsoA X Y → s X = s Y)
    (hm : ∀ X, s (m.c X) = r X) :
    (G.bundle X).obsDefect (G.bundle Y) s (m.arrow f) =
      (F.bundle X).obsDefect (F.bundle Y) r f ∧
    (G.bundle X).obsRank (G.bundle Y) s (m.arrow f) =
      (F.bundle X).obsRank (F.bundle Y) r f := by
  constructor
  · rw [Bundle.obsDefect,m.domain_arrow f hf,hi (m.sub_quot _).some,hm]; rfl
  · rw [Bundle.obsRank,m.im_arrow f hf,hi (m.ciso Y).symm,hi (m.sub_quot _).some,hm,hm]; rfl

end BasedAddMap

namespace BasedMap

variable {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B} {X Y}
variable (m : BasedMap F G) (f : Mor (F.bundle X).gen (F.bundle Y).gen)

theorem obs_arrow_point (hf : (F.bundle X).Rat (F.bundle Y) f)
    (x : Point S) :
    (G.bundle X).obsDefect (G.bundle Y) x (m.arrow f) =
      (F.bundle X).obsDefect (F.bundle Y) (x.restrict m.toMap) f ∧
    (G.bundle X).obsRank (G.bundle Y) x (m.arrow f) =
      (F.bundle X).obsRank (F.bundle Y) (x.restrict m.toMap) f :=
  m.obs_arrow f hf _ _ x.iso (fun _ => rfl)

theorem strictAt_arrow_iff (hf : (F.bundle X).Rat (F.bundle Y) f)
    (x : Point S) :
    (G.bundle X).StrictAt (G.bundle Y) x (m.arrow f) ↔
      (F.bundle X).StrictAt (F.bundle Y) (x.restrict m.toMap) f :=
  ⟨fun h => ⟨hf,(m.obs_arrow_point f hf x).1.symm.trans h.eq⟩,
   fun h => ⟨m.rat_arrow f hf,(m.obs_arrow_point f hf x).1.trans h.eq⟩⟩

theorem strict_arrow (hf : (F.bundle X).Strict (F.bundle Y) f) :
    (G.bundle X).Strict (G.bundle Y) (m.arrow f) :=
  ⟨m.rat_arrow f hf.rat, fun x => (m.strictAt_arrow_iff f hf.rat x).mpr (hf.strictAt _)⟩
