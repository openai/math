module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Upgrade
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Setup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameOps
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSFrame


@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence Function _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea
open La Sel

variable {p : ℕ} [Fact p.Prime]

abbrev through (p : ℕ) [Fact p.Prime] :=
  (EtSite.map (Sp.map (cL p))).comp (enlarge p)

/-- Select an arithmetic comparison. -/
structure Route (F : Coeff p) where
  res : F.Arrow (sea F.U)
  global_eq : res.U = unit F.U
  via (v) : (res.L v).base = through p
  comm : (act (φk p) F.U).comp res = res

abbrev Route.frame {F : Coeff p} (r : Route F) : Frame where
  ar := F.C
  geo := (sea F.U).C
  Φ := (act (φk p) F.U).C
  res := r.res.C
  comm := by rw [← Pocket.Arrow.comp_C, r.comm]


attribute [local irreducible] Pocket.bank Cx.fiber Cx.Hom.comp CxSh.Arrow.rg

abbrev Route.mapFrame {F M : Coeff p} (r : Route F) (s : Route M)
    (h : Pulls F) (f : F.Hom M) : r.frame.Hom s.frame where
  ar := f.C
  geo := (map f.U).C
  res := by
    have eq : s.res.comp f.arrow = (map f.U).arrow.comp r.res := by
      refine h.arrow_ext ?_ (fun v => ?_)
      · rw [Pocket.Arrow.comp_U, Pocket.Arrow.comp_U, r.global_eq, s.global_eq]
        exact (down p).pullAbArrow_nat f.U
      · rw [Pocket.Arrow.comp_L, Pocket.Arrow.comp_L, AbSh.Arrow.comp_base,
          AbSh.Arrow.comp_base, r.via, s.via]
        exact (Geom.id_comp _).trans (Geom.comp_id _).symm
    exact (Pocket.Arrow.comp_C s.res f.arrow).symm.trans
      ((congrArg Pocket.Arrow.C eq).trans (Pocket.Arrow.comp_C ..))
  phi := (Pocket.Arrow.comp_C (act (φk p) M.U) (map f.U).arrow).symm.trans
    ((congrArg Pocket.Arrow.C (nat (φk p) f.U).symm).trans (Pocket.Arrow.comp_C ..))

variable {F : Coeff p}


private lemma period (h : Pulls F) :
    ∃ (B : CoeffG p) (j : F.Arrow B) (Φ : B.Arrow B),
      CompactModel F.U B Φ j.U ∧ Φ.comp j = j ∧
      (∀ v, (j.L v).base = EtSite.map (Sp.map (cL p))) := by
  let B := pack (periodic p) (base F.U)
  obtain ⟨j,ju,jl⟩ := h.arrow_exists (M := B) (unit F.U)
    (fun _ => EtSite.map (Sp.map (cL p))) (fun v => by
      change (down p).comp (periodic p v) = _
      rw [periodic,down,← EtSite.map_comp,← EtSite.map_comp,← Sp.map_comp,← Sp.map_comp,
        cL_comp_ι])
  have hb : B.Pulling (periodic p) := pack_pulling _ _
  obtain ⟨Φ,hu,hl⟩ := hb.arrow_exists (M := B) (actBase (φk p) F.U)
    (fun _ => EtSite.map (Sp.map (φL p).toRingHom)) (fun v => by
      change (EtSite.map (Sp.map (φG p).toRingHom)).comp (periodic p v) = _
      rw [periodic,← EtSite.map_comp,← EtSite.map_comp,← Sp.map_comp,← Sp.map_comp,
        φL_comp_ιg])
  have hm : CompactModel F.U B Φ j.U := by
    rw [ju]
    exact ⟨rfl,fun _ => bijective_id,by rw [hu]; rfl,by rw [hu,act_unit],hb,hl⟩
  refine ⟨B,j,Φ,hm,h.arrow_ext hm.comp (fun v => ?_),jl⟩
  rw [Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, jl, hl, ← EtSite.map_comp, ← Sp.map_comp,
    show (φL p).toRingHom.comp (cL p) = cL p from RingHom.ext (φL_cL p)]


attribute [local semireducible] Pocket.bank
attribute [local irreducible] Frame.Good

lemma route [HS.{0}] [EtLocalBC.{1}] (h : Pulls F) :
    ∃ r : Route F, r.frame.Good := by
  obtain ⟨B,j,Φ,m,comm,jl⟩ := period h
  let u : HS.Data F.U B.U := ⟨j.U,Φ.U,m.comp⟩
  let l (v) : HS.Data (F.L v) (B.L v) :=
    ⟨j.L v, Φ.L v, congrArg (fun z => z.L v) comm⟩
  let f : u.frame.Hom (Frame.both fun v => (l v).frame) :=
    ⟨F.bank.diff,B.bank.diff,j.bank.square.symm,Φ.bank.square.symm⟩
  have hf : (Frame.fib f).Good :=
    Frame.good_fib f
      (HS.good ⟨setupG p,m.base,m.baseF,m.pull⟩)
      (Frame.good_both _ fun v =>
        HS.good ⟨setupL p,jl v,m.baseL v,j.pull_L h m.pulling m.pull v⟩)
  obtain ⟨e,-,et,el,ce,qe⟩ := m.upgrade
  let r : Route F :=
    { res := e.comp j
      global_eq := et
      via v := by rw [Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, jl, el]
      comm := by rw [← Pocket.Arrow.comp_assoc, ← ce, Pocket.Arrow.comp_assoc, comm] }

  let g : (Frame.fib f).Hom r.frame :=
    { ar := .id _
      geo := e.C
      res := (Cx.Hom.comp_id r.frame.res).trans (Pocket.Arrow.comp_C e j)
      phi := by
        change (act (φk p) F.U).C.comp e.C = e.C.comp Φ.C
        rw [← Pocket.Arrow.comp_C, ← ce, Pocket.Arrow.comp_C] }
  exact ⟨r, (g.good_iff_of_qiso Cx.Hom.qiso_id qe).mp hf⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea
