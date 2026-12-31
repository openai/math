module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wheel.Mold
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.TensorPP.PPPull

/-! Transport perfect projections along a tensor functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {r : D → ℝ} (F : TFun C D)
  {X W Z : C} {f : Mor (X ⊗ₒ W) Z} {y : ℝ}

lemma Projects.castPerfect (h : Projects (fun X => r (F X)) f y 0) :
    Projects r ((F.mul _ _).hom ≫ₐ F.map f) y 0 := by
  apply projects_iff_image.mpr
  intro P T L e S η b
  let L' : (P.pull F.toAF).Length :=
    ⟨fun U => L U, L.bot, fun g U => L.add (F.map g) U⟩
  have e' : Eval (fun X => r (F X)) (T.pull F) L' := by
    constructor
    · exact fun _ _ _ h => e.mono h
    · intro B A U
      exact (e.map_hom _ _).trans (e.cyl _ _)
  have b' : Balanced (fun X => r (F X)) (T.pull F) L' (X := X) S y η := by
    intro B U
    rw [T.pull_rect]
    exact le_of_eq_of_le (e.map_hom ..) (b _ _)
  have use := h.image e' b'
  rw [mul_zero] at use
  rw [mul_zero,P.map_seq]
  exact use

end OAI.NumberTheory.Langlands.Transverse

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N N' : Ac.{0}} [Tensor N] [Tensor N'] {a x w b r : N}

open Wheel

lemma cast_parallel (m : IsoA (a ⊗ₒ x) w) (g : Mor (x ⊗ₒ b) r)
    (f : Mor (w ⊗ₒ b) (a ⊗ₒ r))
    (h : m.hom ▷ₐ b ≫ₐ f = (tAssoc ..).hom ≫ₐ a ◁ₐ g)
    (F : TFun N N') :
    Parallel ((F.mul ..).trans (F.iso m)) (F.mul a r)
      ((F.mul ..).hom ≫ₐ F.map g) ((F.mul ..).hom ≫ₐ F.map f) := by
  have hm : F.map m.hom ▷ₐ F b ≫ₐ (F.mul _ _).hom =
      (F.mul _ _).hom ≫ₐ F.map (m.hom ▷ₐ b) := by
    simpa only [F.map_aid] using F.mul_nat m.hom (aid b)
  have hg : F a ◁ₐ F.map g ≫ₐ (F.mul _ _).hom =
      (F.mul _ _).hom ≫ₐ F.map (a ◁ₐ g) := by
    simpa only [F.map_aid] using F.mul_nat (aid a) g
  change (_ ≫ₐ F.map m.hom) ▷ₐ _ ≫ₐ _ = _
  rw [wr_seq,Mor.seq_assoc, ← Mor.seq_assoc (F.map m.hom ▷ₐ _),hm,Mor.seq_assoc,
    ← AF.map_seq,h,AF.map_seq,wl_seq,Mor.seq_assoc,hg]
  simpa only [Mor.seq_assoc] using congrArg (· ≫ₐ F.map (a ◁ₐ g)) (F.assoc a x b)

/-- Neutral projected hinge. -/
structure Die (h : Hinge a w) where
  battery : N
  foil : N
  notch : Mor (h.wing ⊗ₒ battery) foil

namespace Die

variable {h : Hinge a w}

structure Sound (d : Die h) (wt : N → ℝ) : Prop where
  paid : h.fee * wt d.battery = 1
  thin : wt d.foil = 1
  notch : Transverse.Projects wt d.notch h.fee 0

def spin (d : Die h) : Mor (w ⊗ₒ d.battery) (a ⊗ₒ d.foil) :=
  h.merge.inv ▷ₐ _ ≫ₐ (tAssoc ..).hom ≫ₐ a ◁ₐ d.notch

theorem eq_spin (d : Die h) : h.merge.hom ▷ₐ d.battery ≫ₐ d.spin =
    (tAssoc ..).hom ≫ₐ a ◁ₐ d.notch := by
  rw [spin, ← Mor.seq_assoc,← wr_seq]
  simp

open Transverse

/-- Amplify to normalize output thickness instead of battery thickness.
Same calculation as Projects.amp, but on neutral wires not themselves measured. -/
lemma forge (T : WireSys N) (proj : Strong T.mass) (h : Hinge a w) :
    ∃ d : Die h, d.Sound T.mass := by
  obtain ⟨R,e⟩ := proj.all_sizes _ h.pos.le
  obtain ⟨B,f,u,p⟩ := proj.project h.wing R
  obtain ⟨V,i⟩ := proj.all_sizes _ (inv_pos.mpr h.pos).le
  refine ⟨⟨B ⊗ₒ V, (R ⊗ₒ B) ⊗ₒ V, (tAssoc ..).inv ≫ₐ f ▷ₐ V⟩, ?_⟩
  constructor
  · simp [u,i,h.pos.ne']
  · simp [u,e,i,h.pos.ne']
  · rw [e] at p
    change Projects _ ((tAssoc ..).inv ≫ₐ f ▷ₐ V) _ _
    apply projects_iff_image.mpr
    intro Q C L q D η hb
    rw [Q.map_seq, ← C.cyl_assoc D B V, Q.map_inv_hom, ← C.cyl_map, q.cyl,
      T.mass_tensor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.image q hb) (T.mass_nonneg _)

end Die
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Wheel PointJob

namespace Die

def impress {N : Ac.{0}} [Tensor N] {a w : N} {h : Hinge a w}
    (d : Die h) (T : WireSys N) (K : T.pred w) : T.pred (a ⊗ₒ d.foil) :=
  T.map d.spin (T.ten.cyl d.battery K)

end Die

variable [GenericKit.{0}] {B : Backdrop} (o : Outpost B) {a w : B.N} {h : Hinge a w}

namespace Outpost

lemma weight_width : o.sys.mass = fun a => width (o.cast a) := by
  funext a
  exact (WireSys.mass_ofCategory _ (o.fiber a)).trans (len_gen (o.cast a))

lemma cyl_ray (b : B.N) (K : o.sys.pred a) :
    o.sys.ten.cyl b K = ray (o.cast.mul a b).hom K := by
  erw [ray,Sb.tensor_top,← Mor.aid_seq ((gen o.C).map ..)]
  rfl

namespace Forge

variable (d : Die h) (s : d.Sound o.sys.mass)

include s in
lemma pays : Pays (o.cast d.battery) h.fee := by
  rw [weight_width] at s
  exact ⟨h.pos,s.paid⟩

def mark (s : d.Sound o.sys.mass) :
    Potter (o.cast a) (o.cast w) (o.cast (a ⊗ₒ d.foil)) :=
  piece ((o.cast.mul ..).hom ≫ₐ o.cast.map d.spin) (o.cast.mul ..) (pays o d s)

lemma serves : (mark o d s).Serves (o.seam h) h.fee := by
  have good := s
  rw [weight_width] at good
  exact Wheel.serves (pays o d s) (cast_parallel _ _ _ d.eq_spin _) good.thin
    (Transverse.Projects.castPerfect o.cast good.notch)

lemma mirror_eq (K : o.sys.pred a) :
    (mark o d s).mirror.ray K = o.sys.ten.cyl d.foil K :=
  (o.cyl_ray d.foil K).symm

lemma cast_eq (K : o.sys.pred w) :
    (mark o d s).cast K = d.impress o.sys K := by
  change ray _ _ = _
  rw [ray,AF.map_seq,Mor.seq_push,Die.impress,o.cyl_ray]
  rfl

end Forge
end Outpost
end OAI.NumberTheory.Langlands.LatticeModifications
