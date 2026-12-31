module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Sprout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace.HaveComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Fibre
public import OAI.NumberTheory.Langlands.Port.PortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Quality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Extending specialization from a generated system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet
open scoped Pointwise

namespace Sprout

variable {S : RawSpace ℝ} {T : UnitPP ℝ} (P : Sprout S T) {a : Mat}

lemma exists_on (x : P.mobile.pred a) :
    ∃ s, Local s ∧ (P.on s).mem (P.forget x) := by
  let U (s : {s // Local s}) := P.on s.val
  have : Nonempty {s // Local s} := ⟨∅,.empty⟩
  have hd : Directed (· ≤ ·) U :=
    fun s t => ⟨⟨_,s.2.union t.2⟩,
      P.on_mono Set.subset_union_left, P.on_mono Set.subset_union_right⟩
  have h : P.span ≤ ⨆ s, U s := by
    refine P.span_le fun y => ?_
    obtain ⟨s, hs, sy⟩ := S.exists_local y
    exact (le_iSup U ⟨s,hs⟩) (P.on_mem sy)
  obtain ⟨⟨s,hs⟩,hsx⟩ :=
    RawPP.Closed.mem_iSup_of_directed hd |>.mp (h (p := P.forget x) x.2)
  exact ⟨s,hs,hsx⟩

lemma smul_on (x : P.mobile.pred a) {s}
    (hx : (P.on s).mem (P.forget x)) (g : Sym) :
    (P.on (g • s)).mem (P.forget (g • x)) := by
  have h : P.on s ≤ (P.op g).comap (P.on (g • s)) :=
    P.on_le fun hy => by
      change (P.on _).mem ((P.op g) _)
      rw [P.op_sp]
      exact P.on_mem (hy.smul g)
  exact h hx

def raw (h : P.Split) : RawSpace ℝ where
  toMobilePP := P.mobile
  exists_local x := by
    obtain ⟨s,hs,hx⟩ := P.exists_on x
    exact ⟨s,hs,P.supports_on hx⟩
  len_rect x y d := by
    obtain ⟨s,hs,hx⟩ := P.exists_on x
    obtain ⟨t,ht,hy⟩ := P.exists_on y
    obtain ⟨g,l,gx,ly,hd⟩ := d.relocate hs ht
    rw [← gx, ← ly, ← P.len_forget, P.forget.app_rect]
    exact h (hs.smul g) (ht.smul l) hd (P.smul_on _ hx g) (P.smul_on _ hy l)

lemma grow [RawSpace.HaveComplete] [Space.ULExists] [SatTheory]
    (h : P.Split) : ∃ U : Space, Sat U ∧ Nonempty (P.mobile.NomEmb U) := by
  obtain ⟨U,⟨e⟩⟩ := (P.raw h).exists_complete
  obtain ⟨V,⟨Q⟩⟩ := Space.exists_ul UFrame.omega (fun _ => U)
    (by simpa using Cardinal.aleph0_le_continuum)
  exact ⟨V,Q.gaugeSat.sat,⟨Q.diagEmb.comp e⟩⟩

end Sprout
end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end

/-!
# Specializing at a point on all array predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

namespace Fibre

open ArithmeticIntersections Packet Arith
open scoped Ac

variable {R : Arith} {v : R.Place} {s : Specialization v} {e : v.Eval}
variable (P : Fibre s e)

def system : RankPP R.B :=
  (R.obj.seq P.F.toAF).rankPP

def tape : TensorPP P.system.toRawPP :=
  ((TensorPP.ofCategory P.D).pull P.F).pull R.objT

private lemma tape_rect {X Y : R.B} (x : Sb (P.F (R.obj X))) (y : Sb (P.F (R.obj Y))) :
    P.tape.rect (X := X) (Y := Y) x y =
      (P.F.mul _ _).hom.push (Sb.tensor x y) := by
  change (((TensorPP.ofCategory P.D).pull P.F).pull R.objT).rect (X := X) (Y := Y) x y = _
  rw [TensorPP.pull_rect, TensorPP.pull_rect]
  rw [show (R.objT.mul X Y).hom = aid _ from rfl, PP.map_aid]
  apply congrArg (P.F.mul _ _).hom.push
  change (tRight _).sub x ⊓ (tBraid _ _).hom.push ((tRight _).sub y) = _
  rw [← Sb.tensor_top y, Sb.braid_push_tensor, Sb.top_tensor, Sb.tensor_eq_inf]

variable {X Y : R.B}

theorem len_rect (x : P.system.pred X) (y : P.system.pred Y) :
    P.system.len (P.tape.rect x y) = P.system.len x * P.system.len y := by
  erw [P.tape_rect]
  change (len P.D).sb _ = _
  rw [Length.sb_push_monic _ (IsoA.hom_monic _)]
  exact sb_tensor ..

theorem len_top (A : R.Bundle) :
    P.system.len (⊤ : P.system.pred A.inB) = A.rank := by
  change (len P.D).sb (⊤ : Sb (P.F A.obj)) = _
  rw [Length.sb_top, P.rank_bundle]
  exact (len R.G).iso A.iso

/-- Specialization with types convenient for PP. -/
def pixel (x : R.gen.pp.pred X) : P.system.pred X :=
  P.focus X x

section
variable [s.Good] [EvalRank]

theorem len_pixel (x : R.gen.pp.pred X) :
    P.system.len (P.pixel x) = R.gen.rankPP.len x :=
  P.len_focus X x

theorem pixel_rect (x : R.gen.pp.pred X) (y : R.gen.pp.pred Y) :
    P.pixel (R.genTensor.rect x y) = P.tape.rect (P.pixel x) (P.pixel y) := by
  erw [R.genTensor_rect, P.tape_rect]
  exact P.focus_tensor X Y x y

theorem pixel_iso (i : IsoA X Y) (x) :
    P.pixel (R.gen.pp.map i.hom x) = P.system.map i.hom (P.pixel x) := by
  symm
  by_contra hn
  have l : P.system.map i.hom (P.pixel x) ≤ P.pixel (R.gen.pp.map i.hom x) :=
    P.focus_inc i.hom le_rfl
  have h := P.system.strict (lt_of_le_of_ne l hn)
  rw [RawPP.Length.map_iso_hom, P.len_pixel, P.len_pixel] at h
  exact h.ne (R.gen.rankPP.len.map_iso_hom i x).symm

theorem pixel_bot :
    P.pixel (⊥ : R.gen.pp.pred X) = ⊥ := by
  by_contra hn
  have h := P.system.strict (lt_of_le_of_ne bot_le (Ne.symm hn))
  rw [P.len_pixel, RawPP.Length.bot, RawPP.Length.bot] at h
  exact lt_irrefl _ h

theorem pixel_top :
    P.pixel (⊤ : R.gen.pp.pred X) = ⊤ := by
  by_contra hn
  have h := P.system.strict (lt_of_le_of_ne le_top hn)
  rw [P.len_pixel, show P.system.len (⊤ : P.system.pred X) = Bundle.rank X from P.len_top _] at h
  exact h.ne ((len R.G).sb_top _)

theorem pixel_port (i : Port X Y) (x) :
    P.pixel (R.genTensor.port i x) = P.tape.port i (P.pixel x) := by
  induction i with | mk Z u =>
  rw [TensorPP.port_mk, TensorPP.port_mk, P.pixel_iso,
    ← TensorPP.rect_top, P.pixel_rect, P.pixel_top, TensorPP.rect_top]

end

/-- Array system at the point. -/
def array (A : R.Bundle) : RankPP Mat :=
  (A.arrays.seq (R.obj.seq P.F.toAF)).rankPP

variable {A B : R.Bundle} {a : Mat}

def plug (i : Port A.inB B.inB) : (P.array A).Hom (P.array B) :=
  P.tape.arrayPort A.arrays B.arrays i

theorem len_plug_iso (i : IsoA A.inB B.inB) (x : (P.array A).pred a) :
    (P.array B).len (P.plug (.ofIso i) x) = (P.array A).len x := by
  change P.system.len (P.tape.port (Mat.liftPort A.arrays B.arrays (.ofIso i) a) x) = _
  erw [Mat.liftPort_ofIso, TensorPP.port_ofIso, RawPP.Length.map_iso_hom]
  rfl

theorem len_plug_mk (C : R.Bundle) (hc : C.rank = 1)
    (i : IsoA (A.inB ⊗ₒ C.inB) B.inB) (x : (P.array A).pred a) :
    (P.array B).len (P.plug (.mk _ i) x) = (P.array A).len x := by
  change P.system.len (P.tape.port (Mat.liftPort A.arrays B.arrays (.mk _ i) a) x) = _
  erw [Mat.liftPort_mk, TensorPP.port_mk, RawPP.Length.map_iso_hom,
    ← TensorPP.rect_top, P.len_rect, P.len_top, hc, mul_one]
  rfl

def dot (A : R.Bundle) (x : A.arrayPP.pred a) : (P.array A).pred a :=
  P.pixel (X := A.arrays a) x

theorem dot_plug [s.Good] [EvalRank] (i : Port A.inB B.inB) (x : A.arrayPP.pred a) :
    P.dot B (i.arrayPP x) = P.plug i (P.dot A x) :=
  P.pixel_port (Mat.liftPort A.arrays B.arrays i a) x

end Fibre
end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end

/-!
# Root system: the Mega hub at an evaluation point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

open ArithmeticIntersections Packet Arith
open scoped Ac

/-- Compatibility of tensor ports with the array convention (proof
interface). The exact spelling of the last isomorphism is immaterial. -/
class PlugRect : Prop where
  rect {C : Ac} [Tensor C] [QLinear C] {S : PP C} (T : TensorPP S.toRawPP)
    (F G H : AF Mat C) (i : IsoA (F Mat.one ⊗ₒ G Mat.one) (H Mat.one))
    {a b} (x : S.pred (F a)) (y : S.pred (G b)) :
    ∃ u : IsoA (F a ⊗ₒ G b) (H (Mat.prod a b)),
      (S.pull H).rect (T.arrayPort F H (.mk _ i) x)
        (T.arrayPort G H (.mk _ ((tBraid ..).trans i)) y) =
      S.map u.hom (T.rect x y)

namespace Fibre

variable {R : Arith} {W : Wires R} {M : Mega W} [M.Quality]
variable {v : M.S.Place} {s : Specialization v} {e : v.Eval}
variable (P : Fibre s e)

/-- Predicate system of the hub's fibre. -/
@[instance_reducible] def plate : UnitPP ℝ where
  toRankPP := P.array M.hub
  len_one := (P.len_top _).trans M.quality.rank

variable [s.Good] [EvalRank]

/-- The specialization. -/
def root : Sprout M.space P.plate where
  sp x := P.dot M.hub (M.rep x)
  sp_top := by intro a; rw [M.rep.app_top]; exact P.pixel_top
  sp_bot := by intro a; rw [M.rep.app_bot]; exact P.pixel_bot
  inc f x y h := by
    have hm := M.rep.mono h
    rw [M.rep.app_map] at hm
    exact P.focus_inc (A := M.hub.array _) (B := M.hub.array _) (M.hub.arrays.map f) hm
  scale := 1
  nonneg := zero_le_one
  len x := by
    rw [one_mul, ← M.quality.len_rep]
    exact P.len_pixel _
  op g := P.plug (.ofIso (M.quality.lifts g).choose)
  len_op _ _ x := P.len_plug_iso _ x
  op_sp g _ x := by
    rw [← (M.quality.lifts g).choose_spec.app]
    exact (P.dot_plug _ _).symm

theorem side {t z : Set Wire} (ht : Local t) (h : t ⊆ z)
    {A : M.S.Bundle} {i : Port A.inB M.hub.inB} (hi : M.Side z A i) :
    P.root.on t ≤ (P.plug i).range := by
  refine P.root.on_le fun {a x} hx => ?_
  obtain ⟨y,hy⟩ := hi.rep x ht h hx
  exact ⟨P.dot A y, (P.dot_plug i _).symm.trans (congrArg _ hy)⟩

theorem split [PlugRect] : P.root.Split := by
  intro t u ht hu d a b x y hx hy
  obtain ⟨z,hz,hc,i,j⟩ := exists_zone ht hu d
  obtain ⟨m⟩ := M.quality.split hz hc
  obtain ⟨x,rfl⟩ := P.side ht i m.sideL hx
  obtain ⟨y,rfl⟩ := P.side hu j m.sideR hy
  change _ = (P.array M.hub).len _ * (P.array M.hub).len _
  rw [P.len_plug_mk _ m.sideR.rank, P.len_plug_mk _ m.sideL.rank]
  obtain ⟨i,hi⟩ := PlugRect.rect P.tape m.left.arrays m.right.arrays M.hub.arrays m.iso x y
  exact (congrArg (P.system.len (X := _)) hi).trans
    ((P.system.len.map_iso_hom _ _).trans (P.len_rect ..))

end Fibre
end OAI.NumberTheory.Langlands.BlochKato.Spines

end

end
