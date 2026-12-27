module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo

/-! Local frames of holomorphic forms; expansions of smooth forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function Module
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {x : X} {a b : C.Form} {f : X → Y} {c : D.Form}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p q : ℤ}

namespace Scene

open Blade Set

section Combo
variable {ι : Type} [Fintype ι] {z : ι → C.Form}

/-- At an independent holomorphic frame, `delbar` detects holomorphicity
of coefficients. -/
lemma combo_respects (hz : ∀ i, C.Holo (z i) x)
    (hi : LinearIndependent ℂ (fun i => z i x)) {v : ι → X → ℂ}
    (hv : ∀ i, C.SmoothAt (Room ℂ) (v i) x)
    (h : C.delbar (∑ i, v i • z i) x = 0) (i) :
    (C.J x).Blue (C.dv (v i) x) := by
  let J := C.J x
  let l i := J.red (C.dv (v i) x)
  rw [map_sum,Finset.sum_apply] at h
  have e : ∑ i, of (l i) * z i x = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hz i).good.delbar_smul_fn (hv i),(hv i).delbar_fn,(hz i).delbar,smul_zero,add_zero]
  refine J.red_eq_zero.mp (LinearMap.ext fun w => ?_)
  refine Fintype.linearIndependent_iff.mp hi (fun i => l i w) ?_ i
  rw [← map_zero (contract (J.minus w)), ← e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contract_mul,(J.minus_mem w).contract_eq_zero (hz i).right, mul_zero, add_zero,
    contract_of, Turn.minus_apply,(J.red_mem _).red]
  simp
  rfl

lemma holo_combo_iff (hz : ∀ i, C.Holo (z i) x)
    (hi : LinearIndependent ℂ (fun i => z i x)) {v : ι → X → ℂ} :
    C.Holo (∑ i, v i • z i) x ↔ ∀ i, C.HolAt (Salon ℂ) (v i) x := by
  refine ⟨fun h i => ?_, fun h => C.holo_sum fun i _ => (hz i).smul_fn (h i)⟩
  have g := fun i => (hz i).good
  have s := (C.good_combo_iff g hi).mp h.good
  refine ⟨s i,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hz i).eventually),
    C.eventually_linearIndependent g hi,
    eventually_all.mpr (fun i => (s i).eventually), h.eventually_delbar] with y hzy hiy sy dy
  exact combo_respects hzy hiy sy dy i

lemma holo_combo_apply_iff (hz : ∀ i, C.Holo (z i) x)
    (hi : LinearIndependent ℂ (fun i => z i x)) {v : ι → X → ℂ} :
    C.Holo (fun y => ∑ i, v i y • z i y) x ↔ ∀ i, C.HolAt (Salon ℂ) (v i) x := by
  rw [← holo_combo_iff hz hi]
  apply iff_of_eq; congr 1
  funext y
  rw [Finset.sum_apply]; rfl

end Combo

variable {ι : Type} {z : ι → C.Form}

variable (C) in
/-- Local holomorphic cotangent frame. -/
structure Frame (z : ι → C.Form) (x : X) : Prop where
  holo : ∀ i, C.Holo (z i) x
  eventually_deg : ∀ i, ∀ᶠ y in 𝓝 x, Blade.Deg 1 (z i y)
  coframe : (C.J x).Coframe (fun i => read (z i x))

lemma frame_df {u : ι → X → ℂ} (hu : ∀ i, C.HolAt (Salon ℂ) (u i) x)
    (he : (C.J x).Coframe (fun i => C.dv (u i) x)) :
    C.Frame (fun i => C.df (u i)) x := by
  refine ⟨fun i => (hu i).holo_df, fun i => Eventually.of_forall (C.deg_df _).apply,?_⟩
  rw [show (fun i => read (C.df (u i) x)) = _ from
    funext fun i => (hu i).smooth.read_df]
  exact he

namespace Frame
variable (h : C.Frame z x)
include h

lemma good (i) : C.Good (z i) x := (h.holo i).good

lemma deg (i) : Blade.Deg 1 (z i x) := (h.eventually_deg i).self_of_nhds

lemma eq_of (i) : z i x = of (read (z i x)) := by rw [← part_one_read,(h.deg i).eq]

lemma both (i) : (C.J x).Both 1 0 (z i x) := by
  rw [h.eq_of]; exact (h.coframe.blue i).both

lemma linearIndependent [Finite ι] : LinearIndependent ℂ (fun i => z i x) := by
  rw [funext h.eq_of]
  exact h.coframe.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr of_injective)

lemma cdim [Finite ι] : C.cdim x = Nat.card ι := h.coframe.finrank_div

omit h in
lemma mk' [Finite ι] (hz : ∀ i, C.Holo (z i) x)
    (hd : ∀ i, ∀ᶠ y in 𝓝 x, Blade.Deg 1 (z i y))
    (dim : C.cdim x = Nat.card ι)
    (hi : LinearIndependent ℂ (fun i => z i x)) : C.Frame z x := by
  have e (i) : of (read (z i x)) = z i x := by rw [← part_one_read,(hd i).self_of_nhds.eq]
  refine ⟨hz,hd,Turn.coframe_of_linearIndependent (fun i => ?_) dim ?_⟩
  · rw [Turn.blue_iff_right,e]; exact (hz i).right
  · rw [← funext e] at hi
    exact LinearIndependent.of_comp of hi

lemma eventually [Fintype ι] : ∀ᶠ y in 𝓝 x, C.Frame z y := by
  filter_upwards [eventually_all.mpr (fun i => (h.holo i).eventually),
    eventually_all.mpr (fun i => (h.eventually_deg i).eventually_nhds),
    C.eventually_cdim x,C.eventually_linearIndependent h.good h.linearIndependent]
    with y hz hd he hi
  exact mk' hz hd (he.trans h.cdim) hi

lemma mono_eq [LinearOrder ι] (s) :
    pword z s x = mono (fun i => read (z i x)) s :=
  C.pword_mono fun _ _ => h.eq_of _

variable [LinearOrder ι]

lemma holo_pword (s) : C.Holo (pword z s) x := C.holo_pword fun _ _ => h.holo _

lemma both_pword (s : Finset ι) : (C.J x).Both s.card 0 (pword z s x) := by
  rw [h.mono_eq]; exact (C.J x).both_mono h.coframe.blue _

variable [Fintype ι]

lemma linearIndependent_pword : LinearIndependent ℂ (fun s => pword z s x) := by
  rw [funext h.mono_eq]
  exact h.coframe.linearIndependent_mono

lemma right_iff_span {b} : (C.J x).Right 0 b ↔
    b ∈ Submodule.span ℂ (range fun s => pword z s x) := by
  rw [funext h.mono_eq]
  exact h.coframe.right_iff_span

lemma holo_combo {v : Finset ι → X → ℂ} :
    C.Holo (∑ s, v s • pword z s) x ↔ ∀ s, C.HolAt (Salon ℂ) (v s) x :=
  holo_combo_iff h.holo_pword h.linearIndependent_pword

lemma holo_combo_apply {v : Finset ι → X → ℂ} :
    C.Holo (fun y => ∑ s, v s y • pword z s y) x ↔ ∀ s, C.HolAt (Salon ℂ) (v s) x :=
  holo_combo_apply_iff h.holo_pword h.linearIndependent_pword

lemma holo_iff : C.Holo a x ↔
    ∃ v : Finset ι → X → ℂ, (∀ s, C.HolAt (Salon ℂ) (v s) x) ∧
      C.Agree x a (∑ s, v s • pword z s) := by
  refine ⟨fun ha => ?_,fun ⟨_,hv,e⟩ => (h.holo_combo.mpr hv).congr e.symm⟩
  have ex (y) (hy : C.Frame z y ∧ (C.J y).Right 0 (a y)) :
      ∃ u : Finset ι → ℂ, a y = ∑ s, u s • pword z s y := by
    obtain ⟨u,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hy.1.right_iff_span.mp hy.2)
    exact ⟨u,e.symm⟩
  choose! u hu using ex
  let v s y := u y s
  have e : C.Agree x a (∑ s, v s • pword z s) := by
    filter_upwards [h.eventually,ha.eventually_right] with y h1 h2
    rw [Finset.sum_apply]; exact hu y ⟨h1,h2⟩
  exact ⟨v,h.holo_combo.mp (ha.congr e),e⟩

lemma basis_eq (s : Finset ι × Finset ι) :
    (pword z s.1 * C.bar (pword z s.2)) x = h.coframe.basis s := by
  cases s
  rw [Turn.Coframe.basis_apply,Pi.mul_apply,Stage.bar_apply,h.mono_eq,h.mono_eq]

lemma good_iff : C.Good a x ↔
    ∃ v : Finset ι × Finset ι → X → ℂ, (∀ s, C.SmoothAt (Room ℂ) (v s) x) ∧
      C.Agree x a (∑ s, v s • (pword z s.1 * C.bar (pword z s.2))) :=
  C.good_iff_combo (z := fun s : Finset ι × Finset ι => pword z s.1 * C.bar (pword z s.2))
    (fun _ => (h.holo_pword _).good.mul (h.holo_pword _).good.bar)
    (by rw [funext h.basis_eq]; exact Basis.span_eq _)

/-- Smooth frame expansion with smooth Left-0 coefficients. -/
lemma expand (ha : C.Good a x) :
    ∃ b : Finset ι → C.Form, (∀ s, C.Good (b s) x) ∧ (∀ s, C.Left 0 (b s)) ∧
      C.Agree x a (∑ s, pword z s * b s) := by
  obtain ⟨v,hv,e⟩ := h.good_iff.mp ha
  let b s := ∑ t, v (s,t) • C.bar (C.right 0 (pword z t))
  refine ⟨b,fun s => C.good_sum fun t _ =>
    (((h.holo_pword t).good.right 0).bar.smul_fn (hv _)),
    fun s => C.leftTint.deg_sum fun t _ =>
      ((C.right_right 0 _).bar.smul_fn _),?_⟩
  refine e.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [b,Finset.mul_sum]
  filter_upwards [h.eventually] with y hy
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply',Pi.mul_apply,Pi.mul_apply,Pi.smul_apply',mul_smul_comm,Stage.bar_apply,
    Stage.bar_apply,(hy.holo_pword t).agree_right.eq]

end Frame

lemma exists_frame_df [Fintype ι] (h : C.cdim x = Fintype.card ι) :
    ∃ u : ι → X → ℂ, (∀ i, C.HolAt (Salon ℂ) (u i) x) ∧ C.Frame (fun i => C.df (u i)) x := by
  obtain ⟨s,r,hs,-⟩ := C.exists_chart_of_cdim x (0 : ι → ℂ) (by simpa using h)
  refine ⟨_,hs.hol.apply,frame_df hs.hol.apply ?_⟩
  have e : (fun i => C.dv (fun y => s y i) x) =
      (fun i => (LinearMap.proj i).comp (C.dv s x)) :=
    funext fun i => LinearMap.ext (hs.hol.smooth.dv_apply i)
  rw [e]
  exact (Turn.coframe_pi ι).comp hs.hol.respects hs.toLocalIso.bijective

variable (C) in
lemma exists_frame (x : X) : ∃ z : Fin (C.cdim x) → C.Form, C.Frame z x :=
  (exists_frame_df (C := C) (x := x) (ι := Fin (C.cdim x)) (by simp)).elim
    fun _ h => ⟨_,h.2⟩

@[elab_as_elim]
lemma holo_induction {motive : (a : C.Form) → C.Holo a x → Prop}
    (fn : ∀ u (hu : C.HolAt (Salon ℂ) u x), motive (C.fn u) hu.holo_fn)
    (add : ∀ a b (ha : C.Holo a x) (hb : C.Holo b x),
      motive a ha → motive b hb → motive (a+b) (ha.add hb))
    (more : ∀ a u (ha : C.Holo a x) (hu : C.HolAt (Salon ℂ) u x),
      motive a ha → motive (a * C.df u) (ha.mul hu.holo_df))
    (congr : ∀ a b (ha : C.Holo a x) (e : C.Agree x a b),
      motive a ha → motive b (ha.congr e))
    (h : C.Holo a x) : motive a h := by
  obtain ⟨u,hu,hf⟩ := exists_frame_df (C := C) (x := x) (ι := Fin (C.cdim x)) (by simp)
  obtain ⟨v,hv,e⟩ := hf.holo_iff.mp h
  let P b := ∃ hb, motive b hb
  let z i := C.df (u i)
  have word (b) (hb : P b) (l : List (Fin (C.cdim x))) :
      P (b * (l.map z).prod) := by
    induction l generalizing b with
    | nil => simpa
    | cons i l ih =>
      obtain ⟨hb,m⟩ := hb
      rw [List.map_cons,List.prod_cons,← mul_assoc]
      exact ih _ ⟨_,more _ _ hb (hu i) m⟩
  have m : P (∑ s, v s • pword z s) := by
    apply Finset.sum_induction
    · rintro a b ⟨ha,m⟩ ⟨hb,n⟩
      exact ⟨_,add _ _ ha hb m n⟩
    · rw [← map_zero C.fn]
      exact ⟨_,fn 0 (C.holAt_const _)⟩
    · intro s _
      rw [← Stage.fn_mul]
      exact word _ ⟨_,fn _ (hv s)⟩ _
  obtain ⟨hb,m⟩ := m
  exact congr _ _ hb e.symm m

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
