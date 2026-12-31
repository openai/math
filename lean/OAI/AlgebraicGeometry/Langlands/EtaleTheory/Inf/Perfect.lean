module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Crystal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Complex
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Charts

/-!
## Classes in the top layer
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

structure Bud (s : R) (d : ℕ) (x : R →+* A) where
  tip : (dg s d x).ladder.X 0
  tie :
    (dg s d x).ladder.map (.δ 1 0) tip =
    (dg s d x).ladder.map (.δ 1 1) tip

variable {s : R} {d : ℕ} {x : R →+* A}
  (y : R →+* B) (z : R →+* C)
  (f : A →+* B) (hf : ∀ r, f (x r) = y r)
  (g : B →+* C) (hg : ∀ r, g (y r) = z r)

namespace Bud
variable (b : Bud s d x)

def value : Env s (d+1) x (V 0) := ((dg s d x).X 0).inc b.tip

lemma injective : Function.Injective (value (s:=s) (d:=d) (x:=x)) :=
  by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have : a = a' := ((dg s d x).X 0).inj h
    cases this
    rfl

def sprout : (Cx.one (.of (ULift (Red s x)))).Hom (grade s d x) :=
  (dg s d x).ladder.augment (AddMonoidHom.mk' (fun r ↦ r • b.tip) (fun _ _ ↦ add_smul ..))
    (fun r ↦ by
      change (dg s d x).ladder.map _ (r • b.tip) = (dg s d x).ladder.map _ (r • b.tip)
      rw [Diagram.map_smul,Diagram.map_smul,b.tie])

def push : Bud s d y where
  tip := (dgMap s d x y f hf).map 0 b.tip
  tie := by
    let h := dgMap s d x y f hf
    have e (α : Δ 1 2) :
        (dg s d y).ladder.map α (h.map 0 b.tip) =
        h.map 1 ((dg s d x).ladder.map α b.tip) := by
      apply ((dg s d y).X _).inj
      rw [Diagram.inc_map,h.inc,h.inc,Diagram.inc_map]
      exact DFunLike.congr_fun (h.natural α) _
    rw [e,e,b.tie]

lemma push_value :
    (b.push y f hf).value = Env.push x y f hf id dvd_rfl le_rfl b.value := rfl

lemma push_id :
    b.push x (RingHom.id _) (fun _ ↦ rfl) = b := by
  apply injective
  rw [push_value,Env.push_id]; rfl

lemma push_comp (h : ∀ r, g.comp f (x r) = z r) :
    (b.push y f hf).push z g hg = b.push z (g.comp f) h := by
  apply injective
  rw [push_value,push_value,push_value]
  exact DFunLike.congr_fun (Env.push_comp x y z f g hf hg id id dvd_rfl dvd_rfl h le_rfl le_rfl) b.value

lemma commute (a : Red s x) :
    (transport s d x y f hf).f 0 (b.sprout.f 0 ⟨a⟩) =
    (b.push y f hf).sprout.f 0 ⟨Red.push x y f hf dvd_rfl a⟩ :=
  (Diagram.down (dg s d y) 0).injective ((dgMap s d x y f hf).smul 0 a b.tip)

/-- Formula facilitating computations with sprouted cycles. -/
lemma sprout_val (a : Env s (d+1) x (V 0)) :
    entry s (d+1) x 0 ((inc s d x).f 0 (b.sprout.f 0 ⟨Env.red s d x (V 0) a⟩)) =
      a * b.value :=
  ((dg s d x).X 0).inc_smul a b.tip

end Bud

namespace Crystal

variable {W : Type} [CommRing W] {r : R →+* W} {θ : W →+* Red s x} {ξ : W}
  (h : Crystal s x r θ ξ) (d : ℕ)

lemma face_emb {I J : Type} [Nonempty I] [Nonempty J] (α : I → J) (w : W) :
    Env.face s (d+1) x α (h.emb d I w) = h.emb d J w := by
  have e : (Env.face s (d+1) x α).comp (h.emb d I) = h.emb d J := by
    apply h.unique
    · intro; rw [RingHom.comp_apply,h.emb_base,Env.face_c]
    · intro; rw [RingHom.comp_apply,← RingHom.comp_apply,Env.red_face,h.red_emb]
  exact DFunLike.congr_fun e w

def bud : Bud s d x where
  tip := ⟨h.emb d (V 0) (ξ^d), by
    have : h.emb d (V 0) ξ ∈ RingHom.ker (Env.red s d x (V 0)) := by
      rw [RingHom.mem_ker,h.red_emb,h.zero]
    change h.emb d (V 0) _ ∈ RingHom.ker (Env.red s d x (V 0)) ^ d
    rw [map_pow]
    exact Ideal.pow_mem_pow this _⟩
  tie := by
    apply ((dg s d x).X _).inj
    exact (h.face_emb d (Δ.δ 1 0) _).trans (h.face_emb d (Δ.δ 1 1) _).symm

lemma bud_value : (h.bud d).value = h.emb d (V 0) (ξ^d) := rfl

variable {y}

lemma bud_push {Z : Type} [CommRing Z]
    {r' : R →+* Z} {θ' : Z →+* Red s y} {ξ' : Z} (h' : Crystal s y r' θ' ξ')
    (g : W →+* Z) (hr : ∀ a, g (r a) = r' a)
    (hg : ∀ w, θ' (g w) = Red.push x y f hf dvd_rfl (θ w)) (hξ : g ξ = ξ') :
    (h.bud d).push y f hf = h'.bud d := by
  apply Bud.injective
  rw [Bud.push_value,bud_value,bud_value, ← RingHom.comp_apply,
    h.push_emb d (V 0) h' f hf dvd_rfl g hr hg id le_rfl,RingHom.comp_apply,map_pow g,hξ]

end Crystal

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

end
end

/-!
## Calculation on a perfectoid stalk

There is a presentation using no variables; thus the diagram is equivalent
to a constant one.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A W : Type} [CommRing R] [CommRing A] [CommRing W] {d : ℕ}

namespace Tube

variable (X : Tube d A)

abbrev fixed : Diagram d A where
  X _ := X
  face _ := RingHom.id _
  over _ := rfl
  identity _ := rfl
  comp _ _ := rfl

lemma fixed_d (n) (z) :
    X.fixed.down (n+1) (X.fixed.cx.d n z) =
    ∑ i ∈ Finset.range (n+2), sgn i • (X.fixed.down n z : X.Layer) :=
  X.fixed.ladder.d ..

def fixedAug (f : A →+ X.Layer) : (Cx.one (.of (ULift A))).Hom X.fixed.cx :=
  X.fixed.ladder.augment f (fun _ ↦ rfl)

lemma fixed_qi (f : A →+ X.Layer) (hf : Function.Bijective f) :
    (X.fixedAug f).QI := by
  refine Cx.qi_augment _ ?_ ?_ ?_
  · rintro ⟨a⟩ ⟨a'⟩ e
    exact congrArg ULift.up (hf.1 (congrArg ULift.down e))
  · rintro ⟨z⟩ _
    obtain ⟨a,rfl⟩ := hf.2 z
    exact ⟨⟨a⟩,rfl⟩
  · intro n z hz
    have h := X.fixed_d (n+1) z
    rw [hz,map_zero, show n+1+2 = n+2+1 from rfl,Finset.sum_range_succ'] at h
    simp only [sgn_zero,one_smul,sgn_succ,neg_smul,Finset.sum_neg_distrib] at h
    refine ⟨(X.fixed.down n).symm (X.fixed.down (n+1) z),
      (X.fixed.down (n+1)).injective ?_⟩
    rw [X.fixed_d,AddEquiv.apply_symm_apply]
    exact (neg_add_eq_zero.mp h.symm)

end Tube

namespace Crystal
variable {s : R} {x : R →+* A} {r : R →+* W} {θ : W →+* Red s x} {ξ : W}
  (h : Crystal s x r θ ξ) (d : ℕ)

include h

def rel (_h : Crystal s x r θ ξ) (d : ℕ) : Ideal W :=
  Ideal.span {ξ^(d+1), r s}

def Q := W ⧸ h.rel d

instance : CommRing (h.Q d) := inferInstanceAs (CommRing (_ ⧸ _))

def classOf : W →+* h.Q d := Ideal.Quotient.mk _

lemma onto : Function.Surjective (h.classOf d) := Ideal.Quotient.mk_surjective

lemma mk_rel (w) : h.classOf d w = 0 ↔ w ∈ Ideal.span {ξ^(d+1), r s} :=
  Ideal.Quotient.eq_zero_iff_mem

lemma mk_nil : h.classOf d ξ ^ (d+1) = 0 := by
  rw [← map_pow,mk_rel]; exact Ideal.subset_span (Set.mem_insert ..)

lemma mk_s : h.classOf d (r s) = 0 :=
  (h.mk_rel d _).2 (Ideal.subset_span (by simp))

def res : h.Q d →+* Red s x :=
  Ideal.Quotient.lift _ θ (by
    change h.rel d ≤ RingHom.ker θ
    rw [rel, Ideal.span_le]
    rintro _ (rfl|rfl)
    · rw [SetLike.mem_coe,RingHom.mem_ker,map_pow,h.zero, pow_succ, mul_zero]
    · rw [SetLike.mem_coe,RingHom.mem_ker,h.base,Red.mk_s])

lemma res_mk (w) : h.res d (h.classOf d w) = θ w := rfl

lemma res_ker : RingHom.ker (h.res d) = Ideal.span {h.classOf d ξ} := by
  apply le_antisymm
  · intro w
    obtain ⟨w,rfl⟩ := h.onto d w
    rw [RingHom.mem_ker,h.res_mk, ← RingHom.mem_ker,h.ker,Ideal.mem_span_pair,
      Ideal.mem_span_singleton]
    rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,map_mul,h.mk_s,mul_zero,add_zero]
    exact dvd_mul_left _ _
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,h.res_mk,h.zero]

abbrev tube : Tube d (Red s x) where
  T := h.Q d
  p := h.res d
  surj a := by obtain ⟨w,rfl⟩ := h.surj a; exact ⟨h.classOf d w,rfl⟩
  nil := by rw [h.res_ker,Ideal.span_singleton_pow,h.mk_nil]; simp

def gen : (h.tube d).Layer :=
  ⟨h.classOf d ξ ^ d, by
    change _ ∈ RingHom.ker (h.res d) ^ d
    rw [h.res_ker,Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)⟩

def times : Red s x →+ (h.tube d).Layer :=
  AddMonoidHom.mk' (fun a ↦ a • h.gen d) (fun _ _ ↦ add_smul ..)

lemma inc_times (w) :
    (h.tube d).inc (h.times d (h.res d w)) = w * h.classOf d ξ ^ d :=
  (h.tube d).inc_smul w (h.gen d)

lemma cancel (a : W) (ha : r s ∣ a * ξ^d) : r s ∣ a := by
  induction d with
  | zero => rwa [pow_zero,mul_one] at ha
  | succ d ih =>
    apply ih; apply h.regular
    rwa [mul_comm, mul_assoc, ← pow_succ]

lemma times_bij : Function.Bijective (h.times d) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨w,rfl⟩ := h.surj a
    intro ha
    have e := h.inc_times d (h.classOf d w)
    rw [h.res_mk,ha,map_zero, ← map_pow, ← map_mul] at e
    obtain ⟨p,q,hpq⟩ := Ideal.mem_span_pair.mp ((h.mk_rel d _).1 e.symm)
    have : r s ∣ w - p * ξ := by
      apply h.cancel d
      rw [sub_mul,mul_assoc,← pow_succ', ← hpq,add_sub_cancel_left]
      exact dvd_mul_left _ _
    rcases this with ⟨a,ha⟩
    rw [sub_eq_iff_eq_add.mp ha,map_add,map_mul,map_mul,h.zero,mul_zero,add_zero,h.base,Red.mk_s,zero_mul]
  · intro a
    have hmem := (h.tube d).mem a
    change _ ∈ RingHom.ker (h.res d) ^ d at hmem
    rw [h.res_ker,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hmem
    obtain ⟨w,hw⟩ := hmem
    exact ⟨h.res d w,(h.tube d).inj (by rw [h.inc_times,hw,mul_comm])⟩

def present : Charts s ((Red.mk s x).comp x) (h.tube d).fixed where
  c _ := (h.classOf d).comp r
  cs _ := h.mk_s d
  face_c _ _ := rfl
  pc _ := RingHom.ext (h.base)
  I := Empty
  w := Empty.elim
  v _ _ := Empty.elim
  face_v _ _ a := a.elim
  pv _ _ a := a.elim
  lift Y y _ ys hy _ := by
    obtain ⟨g,⟨hc,hp⟩,_⟩ := h.lifts Y.p y (RingHom.id _) Y.surj ⟨_,Y.nil⟩ ys
      (fun t ↦ DFunLike.congr_fun hy.symm t)
    have k : h.rel d ≤ RingHom.ker g := by
      rw [rel,Ideal.span_le]
      rintro _ (rfl|rfl)
      · have hξ : g ξ ∈ RingHom.ker Y.p := by rw [RingHom.mem_ker,hp,h.zero]; rfl
        have := Ideal.pow_mem_pow hξ (d+1)
        rw [Y.nil] at this
        rw [SetLike.mem_coe,RingHom.mem_ker,map_pow]
        exact this
      · rw [SetLike.mem_coe,RingHom.mem_ker,hc,ys]
    refine ⟨Ideal.Quotient.lift _ g (fun _ ha ↦ k ha), RingHom.ext ?_, hc,
      fun _ a ↦ a.elim⟩
    intro z
    obtain ⟨w,rfl⟩ := h.onto d z
    exact hp w
  unique Y f g hf hg hc _ := by
    let y := f.comp ((h.classOf d).comp r)
    have ys : y s = 0 := by
      rw [show y s = f (h.classOf d (r s)) from rfl,h.mk_s,map_zero]
    have e : f.comp (h.classOf d) = g.comp (h.classOf d) := by
      have sq (t) : RingHom.id _ (Red.mk s x (x t)) = Y.p (y t) := by
        rw [RingHom.id_apply, ← h.base]
        exact DFunLike.congr_fun hf.symm (h.classOf d _)
      exact (h.lifts Y.p y _ Y.surj ⟨_,Y.nil⟩ ys sq).unique
        ⟨fun _ ↦ rfl, fun w ↦ DFunLike.congr_fun hf (h.classOf d w)⟩
        ⟨fun t ↦ (hc t).symm, fun w ↦ DFunLike.congr_fun hg (h.classOf d w)⟩
    ext z
    obtain ⟨w,rfl⟩ := h.onto d z
    exact DFunLike.congr_fun e w

def phi : (h.tube d).fixed.Hom (dg s d x) (RingHom.id _) where
  g n := Ideal.Quotient.lift _ (h.emb d (V n)) (fun _ ha ↦ h.ker_emb_ge d _ ha)
  over n := by
    ext z
    obtain ⟨w,rfl⟩ := h.onto d z
    exact h.red_emb d _ w
  natural α := by
    ext z
    obtain ⟨w,rfl⟩ := h.onto d z
    exact h.face_emb d α w

/-- The top layer at a crystalline point is a copy of the reduction ring,
concentrated up to quasi-isomorphism in degree zero. -/
public lemma sprout_qi : (h.bud d).sprout.QI := by
  have gen : (h.phi d).map 0 (h.gen d) = (h.bud d).tip := by
    apply ((dg s d x).X 0).inj
    rw [Diagram.Hom.inc,show (h.tube d).inc (h.gen d) = h.classOf d (ξ^d) by rw [map_pow]; rfl]
    rfl
  have e : (h.phi d).chain.comp ((h.tube d).fixedAug (h.times d)) = (h.bud d).sprout := by
    ext n z
    cases n with
    | zero =>
      change ULift.up ((h.phi d).map 0 (z.down • h.gen d)) =
        ULift.up (z.down • (h.bud d).tip)
      rw [Diagram.Hom.smul,gen]
      rfl
    | succ n => rw [show z = 0 from rfl,map_zero,map_zero]
  rw [← e]
  exact ((h.present d).qi (charts s d x) (h.phi d) (fun n t ↦ h.emb_base d (V n) t)).comp
    ((h.tube d).fixed_qi _ (h.times_bij d))

end Crystal
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
