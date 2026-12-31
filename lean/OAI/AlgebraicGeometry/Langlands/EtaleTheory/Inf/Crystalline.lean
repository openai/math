module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Perfect

/-!
# The full crystalline calculation

Using the associated graded calculation from `Perfect`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A : Type} [CommRing R] [CommRing A]

instance (s : R) (x : R →+* A) (i : ℕ) : Subsingleton ((box s 0 x).X i) :=
  (entry s 0 x i).injective.subsingleton

namespace Crystal

variable {s : R} {x : R →+* A}
  {W : Type} [CommRing W] {r : R →+* W} {θ : W →+* Red s x} {ξ : W}
  (h : Crystal s x r θ ξ)

/-- The degree-zero cochain supplied by any element of W. -/
def put : ∀ d : ℕ, W →+ (box s d x).X 0
  | 0 => 0
  | d+1 => (entry s (d+1) x 0).symm.toAddMonoidHom.comp (h.emb d (V 0)).toAddMonoidHom

lemma entry_put (d : ℕ) (w) :
    entry s (d+1) x 0 (h.put (d+1) w) = h.emb d (V 0) w := rfl

lemma cycle_put (d : ℕ) (w) :
    (box s d x).d 0 (h.put d w) = 0 := by
  cases d with
  | zero => exact Subsingleton.elim ..
  | succ d =>
    apply (entry ..).injective
    simp [entry_d,Finset.sum_range_succ,sgn,entry_put,h.face_emb]

lemma cup_put (d : ℕ) (w w') :
    (mulbox s d x).cup rfl (h.put d w) (h.put d w') = h.put d (w*w') := by
  cases d with
  | zero => exact Subsingleton.elim ..
  | succ d =>
    apply (entry ..).injective
    rw [entry_cup,entry_put,entry_put,h.face_emb,h.face_emb]
    exact (map_mul ..).symm

lemma sum_put (d : ℕ) (w) :
    (inc s d x).f 0 ((h.bud d).sprout.f 0 ⟨θ w⟩) =
    h.put (d+1) (w*ξ^d) := by
  apply (entry ..).injective
  rw [entry_put,map_mul, ← h.bud_value, ← Bud.sprout_val,h.red_emb]

lemma step_put {B Z : Type} [CommRing B] [CommRing Z]
    {t : R} {y : R →+* B} {r' : R →+* Z} {θ' : Z →+* Red t y} {ξ' : Z}
    (h' : Crystal t y r' θ' ξ')
    (f : A →+* B) (hf : ∀ a, f (x a) = y a) (hs : t ∣ s)
    (g : W →+* Z) (hr : ∀ a, g (r a) = r' a)
    (hg : ∀ w, θ' (g w) = Red.push x y f hf hs (θ w))
    {d e : ℕ} (hd : e ≤ d) (w) :
    (step x y f hf hs hd).f 0 (h.put d w) = h'.put e (g w) := by
  cases e
  · exact Subsingleton.elim ..
  cases d
  · omega
  apply (entry ..).injective
  rw [entry_step,entry_put,entry_put]
  exact DFunLike.congr_fun (h.push_emb _ _ h' f hf hs g hr hg id hd) w

lemma cut_put (d : ℕ) (w) : (cut s d x).f 0 (h.put (d+1) w) = h.put d w :=
  h.step_put h (RingHom.id _) (fun _ ↦ rfl) dvd_rfl (RingHom.id _) (fun _ ↦ rfl)
    (fun _ ↦ by rw [Red.push_id]; rfl) _ _

lemma put_zero (d : ℕ) (w) :
    h.put d w = 0 ↔ w ∈ Ideal.span {ξ^d, r s} := by
  induction d generalizing w with
  | zero =>
    refine iff_of_true (Subsingleton.elim ..) ?_
    rw [Ideal.mem_span_pair]
    exact ⟨w,0,by simp⟩
  | succ d ih =>
    have rel : ∀ w, w ∈ Ideal.span {ξ^(d+1), r s} → h.put (d+1) w = 0 := by
      intro w hw
      apply (entry ..).injective
      rw [entry_put,map_zero]
      exact h.ker_emb_ge d _ hw
    refine ⟨fun hw ↦ ?_, rel w⟩
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ((ih w).mp (by rw [← cut_put,hw,map_zero]))
    have hb : b*r s ∈ Ideal.span {ξ^(d+1), r s} := Ideal.mem_span_pair.mpr ⟨0,b,by simp⟩
    rw [map_add,rel _ hb,add_zero, ← sum_put] at hw
    let c := (Cx.one (.of (ULift (Red s x)))).cls (i:=0) ⟨θ a⟩ rfl
    have hc : c = 0 := (h.sprout_qi d 0).1 ((ses s d x).injective (by
      unfold c
      rw [map_zero,map_zero,Cx.Hom.H_cls,Cx.Hom.H_cls]
      exact (Cx.cls_congr _ hw).trans (Cx.cls_zero _)))
    have ha : θ a = 0 := congrArg ULift.down (Cx.eq_zero_of_cls _ hc)
    rw [← RingHom.mem_ker,h.ker,Ideal.mem_span_pair] at ha
    apply Ideal.add_mem _ _ hb
    obtain ⟨u,v,rfl⟩ := ha
    exact Ideal.mem_span_pair.mpr ⟨u,v * ξ^d, by rw [add_mul,pow_succ',mul_assoc u,mul_right_comm v]⟩

lemma put_cycle (d : ℕ) (a) (ha : (box s d x).d 0 a = 0) : ∃ w, h.put d w = a := by
  induction d with
  | zero => exact ⟨0,Subsingleton.elim ..⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih _ ((cut s d x).cocycle ha)
    obtain ⟨g,hg⟩ := ((ses s d x 0).exact (a - h.put (d+1) w)).mp
      (by rw [map_sub,cut_put,hw,sub_self])
    obtain ⟨c,hc⟩ := (h.sprout_qi d 0).2
      ((grade s d x).cls g ((ses s d x).cocycle_of (by rw [hg,map_sub,ha,cycle_put,sub_self])))
    have e := congrArg (grade s d x).H0 hc
    rw [Cx.Hom.H0,Cx.H0_cls] at e
    rw [← e] at hg
    obtain ⟨u,hu⟩ := show ∃ u, ULift.up u = Cx.H0 _ c from ⟨_,rfl⟩
    obtain ⟨y,rfl⟩ := h.surj u
    rw [← hu,sum_put] at hg
    exact ⟨y*ξ^d + w, by rw [map_add,hg,sub_add_cancel]⟩

include h in
lemma higher (d i : ℕ) : Subsingleton ((box s d x).H (i+1)) := by
  induction d with
  | zero => exact Cx.subsingleton ..
  | succ d ih =>
    refine ⟨fun a b ↦ sub_eq_zero.mp ?_⟩
    obtain ⟨g,hg⟩ := ((ses s d x).exact_middle _ (a-b)).mp (ih.elim _ _)
    obtain ⟨c,rfl⟩ := (h.sprout_qi d _).2 g
    rw [Subsingleton.elim c 0,map_zero,map_zero] at hg
    exact hg.symm

variable (d : ℕ) {B : Type} [CommRing B]
  (q : W →+* B) (qs : Function.Surjective q)
  (qk : RingHom.ker q = Ideal.span {ξ^d,r s})


include qs qk

def putQ : B →+ (box s d x).X 0 :=
  AddMonoidHom.liftOfRightInverse q.toAddMonoidHom (fun b ↦ (qs b).choose)
    (fun b ↦ (qs b).choose_spec)
    ⟨h.put d, fun w hw ↦ (h.put_zero ..).mpr (qk ▸ (show w ∈ RingHom.ker q from hw))⟩

lemma putQ_q (w) : h.putQ d q qs qk (q w) = h.put d w := by
  change h.put d (qs (q w)).choose = _
  rw [← sub_eq_zero, ← map_sub,put_zero,← qk,RingHom.mem_ker,map_sub,(qs _).choose_spec,sub_self]

/-- The canonical quotient maps to the envelope complex. -/
def includeQ : (Cx.one (.of (ULift B))).Hom (box s d x) :=
  Cx.augment (AddMonoidHom.mk' (fun b ↦ h.putQ d q qs qk b.down) (fun _ _ ↦ map_add ..))
    (by
      rintro ⟨b⟩
      obtain ⟨w,rfl⟩ := qs b
      change (box ..).d 0 (h.putQ d q qs qk (q w)) = _
      rw [putQ_q,cycle_put])

lemma includeQ_q (w) :
    (h.includeQ d q qs qk).f 0 ⟨q w⟩ = h.put d w :=
  h.putQ_q d q qs qk w

lemma includeQ_qi : (h.includeQ d q qs qk).QI := by
  refine Cx.qi_augment _ ?_ ?_ ?_
  · rw [injective_iff_map_eq_zero]
    rintro ⟨b⟩
    obtain ⟨w,rfl⟩ := qs b
    rw [includeQ_q,put_zero,← qk,RingHom.mem_ker]
    exact congrArg ULift.up
  · intro a ha
    obtain ⟨w,rfl⟩ := h.put_cycle d a ha
    exact ⟨⟨q w⟩,h.includeQ_q d q qs qk w⟩
  · intro i a ha
    exact (box ..).exact_of_cls ((h.higher d i).elim ((box ..).cls a ha) 0)

end Crystal
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
