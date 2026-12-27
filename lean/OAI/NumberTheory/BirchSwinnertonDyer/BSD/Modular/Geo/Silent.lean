module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Kum

/-!
# Specializing classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

variable {q : Nat.Primes} {m : ℕ}

lemma prime_pos (hm : ¬ q.val ∣ m) : 0 < m :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))

section Close

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

lemma close_power [CompleteSpace F] (hm : (m : Res F) ≠ 0)
    {a b : F} (h : ‖a-b‖ < ‖b‖) :
    ∃ c, Red c 1 ∧ c^m*b = a := by
  have hb := (norm_nonneg _).trans_lt h
  have hne := norm_pos_iff.mp hb
  have : Red (a/b) (1^m) := by
    rw [one_pow, Red.close_iff, div_sub_one hne, norm_div,div_lt_one hb]
    exact h
  obtain ⟨c,hc,e⟩ := this.root hm one_ne_zero
  exact ⟨_,hc,(eq_div_iff hne).mp e⟩

lemma Kum.Rep.close [CompleteSpace F] (hm : (m : Res F) ≠ 0)
    {x y : Kum m F} {a b} (hx : x.Rep a) (hy : y.Rep b) (h : ‖a-b‖ < ‖b‖) : x = y := by
  obtain ⟨c,-,e⟩ := close_power hm h
  exact (hx.eq_iff hy).mpr ⟨_,e⟩

lemma tame_res (F : Type*) [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (Cp q) F] (hm : ¬ q.val ∣ m) : (m : Res F) ≠ 0 := by
  have := Res.charP q F
  exact mt (CharP.cast_eq_zero_iff _ q.val m).mp hm

end Close

namespace Widget

variable {L M : Type} [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]

/-- Trivial in the completed field. -/
def Silent (v : Widget q L) (x : Kum m L) : Prop :=
  Kum.map v.pt x = 0

variable {v : Widget q L} {x y : Kum m L}

lemma silent_sub : v.Silent (x-y) ↔ Kum.map v.pt x = Kum.map v.pt y := by
  rw [Silent,map_sub,sub_eq_zero]

lemma Silent.zero : v.Silent (0 : Kum m L) := map_zero _

lemma Silent.add (h : v.Silent x) (g : v.Silent y) : v.Silent (x+y) := by
  rw [Silent,map_add,h,g,add_zero]
lemma Silent.neg (h : v.Silent x) : v.Silent (-x) := by rw [Silent,map_neg,h,neg_zero]
lemma Silent.sub (h : v.Silent x) (g : v.Silent y) : v.Silent (x-y) :=
  silent_sub.mpr (Eq.trans h (Eq.symm g))

lemma Silent.nsmul (h : v.Silent x) (n : ℕ) : v.Silent (n • x) := by
  rw [Silent,map_nsmul,h,smul_zero]
lemma Silent.zsmul (h : v.Silent x) (n : ℤ) : v.Silent (n • x) := by
  rw [Silent,map_zsmul,h,smul_zero]

lemma Silent.coprime {n : ℕ} (hn : n.Coprime m) (h : v.Silent (n • x)) : v.Silent x := by
  rw [Silent,map_nsmul] at h
  apply ((ZMod.isUnit_iff_coprime _ _).mpr hn).smul_left_cancel.mp
  rwa [smul_zero,Nat.cast_smul_eq_nsmul]

lemma Silent.sum {ι : Type*} (s : Finset ι) (x : ι → Kum m L)
    (h : ∀ i ∈ s, v.Silent (x i)) : v.Silent (∑ i ∈ s, x i) := by
  rw [Silent,map_sum]
  exact Finset.sum_eq_zero h

section Map
variable {w : Widget q M} {H : Type*} [FunLike H L M] [RingHomClass H L M]

lemma Silent.map (h : v.Silent x) (f : H) (hf : ∀ a, w (f a) = v a) :
    w.Silent (Kum.map f x) := by
  obtain ⟨i, _, hi⟩ := v.extend (w.pt.toRingHom.comp (f : L →+* M))
    fun a => (w.norm_pt _).trans (hf a)
  rw [Silent,Kum.map_comm f w.pt v.pt i (fun a => (hi a).symm),h,map_zero]

lemma silent_map_iff (f : H) (hf : ∀ a, w (f a) = v a) (hd : w.Densifies f) :
    w.Silent (Kum.map f x) ↔ v.Silent x := by
  obtain ⟨i,hni,hi⟩ := v.extend (w.pt.toRingHom.comp (f : L →+* M))
    fun a => (w.norm_pt _).trans (hf a)
  have hs : Function.Surjective i := fun z =>
    closure_minimal (by rintro _ ⟨a,rfl⟩; exact ⟨_,hi a⟩)
      (AddMonoidHomClass.isometry_of_norm i hni).isClosedEmbedding.isClosed_range
      ((w.densifies_iff _).mp hd z)
  rw [Silent,Kum.map_comm f w.pt v.pt i (fun a => (hi a).symm)]
  exact map_eq_zero_iff _ (Kum.map_bijective ⟨i.injective,hs⟩).injective

lemma silent_twist_iff [IsArtinianRing L] {σ : Gq q}
    (f : L ≃+* M) (hf : Above σ f) :
    w.Silent (Kum.map f x) ↔ (w.twist hf).Silent x :=
  silent_map_iff f (fun _ => rfl) fun a _ h => by
    obtain ⟨b,rfl⟩ := f.surjective a
    exact ⟨b,by rwa [sub_self,map_zero]⟩

end Map

lemma silent_rep {a} (h : x.Rep a) :
    v.Silent x ↔ ∃ c, c^m = v.pt a := (h.map v.pt).zero_iff

lemma eq_of_close (hm : ¬ q.val ∣ m) {a b} (hx : x.Rep a) (hy : y.Rep b)
    (h : v (a-b) < v b) :
    Kum.map v.pt x = Kum.map v.pt y :=
  (hx.map v.pt).close (tame_res _ hm) (hy.map v.pt)
    (by rwa [← map_sub,norm_pt,norm_pt])

lemma silent_approx (hm : ¬ q.val ∣ m) {a} (hx : x.Rep a)
    (b : L) (h : v (a - b^m) < v a) : v.Silent x := by
  have e : ‖v.pt (b^m)‖ = ‖v.pt a‖ := NA.eq (by rwa [norm_sub_rev,← map_sub,norm_pt,norm_pt])
  obtain ⟨c,_,ec⟩ := close_power (a := v.pt a) (b := v.pt (b^m)) (tame_res _ hm)
    (by rwa [e, ← map_sub,norm_pt,norm_pt])
  exact (silent_rep hx).mpr ⟨c*v.pt b, by rwa [mul_pow,← map_pow]⟩

lemma silent_iff (hm : ¬ q.val ∣ m) {a} (hx : x.Rep a) :
    v.Silent x ↔ ∃ b, v (a - b^m) < v a := by
  refine ⟨fun h => ?_, fun ⟨_,h⟩ => silent_approx hm hx _ h⟩
  obtain ⟨c,hc⟩ := (silent_rep hx).mp h
  let S := {z | ‖v.pt a - z^m‖ < v a}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hne : S.Nonempty := ⟨c, by
    change ‖_‖ < _
    rw [hc, sub_self,norm_zero]
    exact v.pos_unit hx.isUnit⟩
  obtain ⟨_,hb,b,rfl⟩ := v.dense.inter_open_nonempty _ ho hne
  exact ⟨b,by rw [← norm_pt,map_sub,map_pow]; exact hb⟩

lemma silent_constant (hm : ¬ q.val ∣ m) {a} (hx : x.Rep a)
    (c : ℂ) (h : v (a - algebraMap ℂ L c) < v a) : v.Silent x := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (prime_pos hm)
  rw [map_pow] at h
  exact silent_approx hm hx _ h

/-- Values belong to the ground value set. -/
def Level (v : Widget q L) : Prop := ∀ a, ∃ c : ℂ, ‖atPlace q c‖ = v a

lemma Prox.kum_eq (hm : ¬ q.val ∣ m) (hv : v.Level)
    {H H' : Type*} [FunLike H M L] [RingHomClass H M L] [FunLike H' M L] [RingHomClass H' M L]
    {f : H} {g : H'} (h : v.Prox f g) {σ : Gq q} (hf : Above σ f) (x : Kum m M) :
    Kum.map v.pt (Kum.map f x) = Kum.map v.pt (Kum.map g x) := by
  obtain ⟨u,rfl⟩ := Kum.surjective _ x
  obtain ⟨c,hc⟩ := hv (f u)
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (prime_pos hm)
  have hp : 0 < v (f u) := v.pos_unit (u.isUnit.map f)
  have hne : b ≠ 0 := by
    rintro rfl
    rw [← hc, zero_pow (prime_pos hm).ne', map_zero,norm_zero] at hp
    exact hp.false
  let w := ((isUnit_iff_ne_zero.mpr (inv_ne_zero hne)).map (algebraMap ℂ M)).unit
  have e : Kum.unit m (w^m*u) = Kum.unit m u := by
    rw [Kum.unit_mul,Kum.unit_pow,Kum.kill,zero_add]
  have en : v (f (↑(w^m*u))) = 1 := by
    change v (f ((algebraMap ℂ M b⁻¹)^m * ↑u)) = 1
    rw [← map_pow, map_mul,map_mul,hf, scalar,norm_atGal,inv_pow,map_inv₀,norm_inv,hc,
      inv_mul_cancel₀ hp.ne']
  rw [← e]
  apply eq_of_close hm ((Kum.rep_unit _ _).map f) ((Kum.rep_unit _ _).map g)
  rw [← h.norm, en]
  exact h.near _ en.le

variable {ι : Type*} [Fintype ι]

lemma row_cancel {A B : Type*} [AddCommGroup A] [AddCommGroup B] (r : ι → ι → Prop)
    (x : ι → A) (h : ∀ w : ι → ℤ, (∀ i j, r i j → w i = w j) → ∑ i, w i • x i = 0)
    (f : ι → A →+ B) (hf : ∀ i j, r i j → f i = f j) :
    ∑ i, f i (x i) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_eq_zero
  intro g _
  have hx : ∑ i with f i = g, x i = 0 := by
    have := h (fun i => if f i = g then 1 else 0) (fun i j e => by rw [hf i j e])
    simpa only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter] using this
  rw [← map_zero g, ← hx, map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- A criterion for cancellation in specializations, also used in holonomy. -/
def Row (v : Widget q L) (f : ι → (M ≃+* L)) (x : ι → Kum m M) : Prop :=
  ∀ w : ι → ℤ, (∀ i j, v.Prox (f i) (f j) → w i = w j) → ∑ i, w i • x i = 0

lemma Row.silent (hm : ¬ q.val ∣ m) (hv : v.Level)
    {f : ι → (M ≃+* L)} {x : ι → Kum m M} (h : v.Row f x)
    (hf : ∀ i, ∃ σ : Gq q, Above σ (f i)) :
    v.Silent (∑ i, Kum.map (f i) (x i)) := by
  rw [Silent,map_sum]
  refine row_cancel (fun i j => v.Prox (f i) (f j)) x h
    (fun i => (Kum.map v.pt).comp (Kum.map (f i))) ?_
  intro i j e
  obtain ⟨_,hi⟩ := hf i
  ext y
  exact e.kum_eq hm hv hi y

end Widget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
