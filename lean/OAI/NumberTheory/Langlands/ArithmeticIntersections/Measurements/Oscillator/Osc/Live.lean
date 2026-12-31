module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Chart

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L : Type} {M : Osc p L} {R : ℝ → L → L → Prop}
variable {o a : Var} {l : L} {t : ℝ} {b : Bool} {P : Poly p Var}

variable {ι : Type*} {Q : Poly p Var} {Z W : L → Poly p Var} {r : L → L → Prop}

lemma here_C (a : QpBar p) : M.Here t l (C a) := by
  rw [Here, show M.chart t l (C a) = C a from (M.chart t l).commutes a]
  exact uses_C _

lemma here_zero : M.Here t l 0 := by simp [Here]

lemma here_one : M.Here t l 1 := by simp [Here]

lemma Here.add (h : M.Here t l P) (h' : M.Here t l Q) : M.Here t l (P+Q) := by
  rw [Here,map_add]; exact Uses.add h h'

lemma Here.neg (h : M.Here t l P) : M.Here t l (-P) := by
  rw [Here,map_neg]; exact Uses.neg h

lemma Here.sub (h : M.Here t l P) (h' : M.Here t l Q) : M.Here t l (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Here.mul (h : M.Here t l P) (h' : M.Here t l Q) : M.Here t l (P*Q) := by
  rw [Here,map_mul]; exact Uses.mul h h'

lemma Here.pow (h : M.Here t l P) (n : ℕ) : M.Here t l (P^n) := by
  rw [Here,map_pow]; exact Uses.pow h _

lemma here_sum {s : Finset ι} {f : ι → Poly p Var}
    (h : ∀ i ∈ s, M.Here t l (f i)) : M.Here t l (∑ i ∈ s, f i) :=
  s.sum_induction f (M.Here t l) (fun _ _ ↦ Here.add) here_zero h

lemma here_prod {s : Finset ι} {f : ι → Poly p Var}
    (h : ∀ i ∈ s, M.Here t l (f i)) : M.Here t l (∏ i ∈ s, f i) :=
  s.prod_induction f (M.Here t l) (fun _ _ ↦ Here.mul) here_one h

lemma here_bind_on {σ : Type} {P : Poly p σ} {f : σ → Poly p Var} {S : Set σ}
    (h : Uses P S) (hf : ∀ x ∈ S, M.Here t l (f x)) : M.Here t l (bind₁ f P) :=
  h.map (f := (M.chart t l).comp (bind₁ f)) fun x hx ↦ by
    rw [AlgHom.comp_apply, bind₁_X_right]
    exact hf x hx

lemma here_bind {σ : Type} (P : Poly p σ) {f : σ → Poly p Var}
    (hf : ∀ x, M.Here t l (f x)) : M.Here t l (bind₁ f P) :=
  here_bind_on uses_univ fun _ _ ↦ hf _

lemma Live.mono (h : M.Live t r Z) {r' : L → L → Prop} (hle : ∀ {l l'}, r' l l' → r l l') :
    M.Live t r' Z :=
  ⟨h.here, fun h' ↦ h.control (hle h')⟩

lemma Live.dom (h : M.Live t r Z) (hM : M.Valid) (l : L) : Uses (Z l) M.dom :=
  (h.here l).dom hM

lemma live_control_C {a : L → QpBar p} (h : ∀ {l l'}, r l l' → a l = a l') :
    M.Live t r (fun l ↦ C (a l)) where
  here _ := here_C _
  control {l l'} hr := by
    show M.chart t l (C (a l)) = _
    rw [h hr]
    exact ((M.chart t l).commutes _).trans ((M.chart t l').commutes _).symm

lemma live_C (a : QpBar p) : M.Live t r (fun _ ↦ C a) :=
  live_control_C (fun _ ↦ rfl)

lemma live_zero : M.Live t r 0 := ⟨fun _ ↦ here_zero, by simp⟩

lemma live_one : M.Live t r 1 := ⟨fun _ ↦ here_one, by simp⟩

lemma Live.add (h : M.Live t r Z) (h' : M.Live t r W) : M.Live t r (Z+W) where
  here l := (h.here l).add (h'.here l)
  control hr := by simp only [Pi.add_apply, map_add, h.control hr, h'.control hr]

lemma Live.mul (h : M.Live t r Z) (h' : M.Live t r W) : M.Live t r (Z*W) where
  here l := (h.here l).mul (h'.here l)
  control hr := by simp only [Pi.mul_apply, map_mul, h.control hr, h'.control hr]

lemma Live.neg (h : M.Live t r Z) : M.Live t r (-Z) where
  here l := (h.here l).neg
  control hr := by simp only [Pi.neg_apply, map_neg, h.control hr]

lemma Live.sub (h : M.Live t r Z) (h' : M.Live t r W) : M.Live t r (Z-W) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Live.pow (h : M.Live t r Z) (n : ℕ) : M.Live t r (Z^n) where
  here l := (h.here l).pow n
  control hr := by simp only [Pi.pow_apply, map_pow, h.control hr]

lemma live_sum {s : Finset ι} {f : ι → L → Poly p Var}
    (h : ∀ i ∈ s, M.Live t r (f i)) : M.Live t r (∑ i ∈ s, f i) :=
  s.sum_induction f (M.Live t r) (fun _ _ ↦ Live.add) live_zero h

lemma live_prod {s : Finset ι} {f : ι → L → Poly p Var}
    (h : ∀ i ∈ s, M.Live t r (f i)) : M.Live t r (∏ i ∈ s, f i) :=
  s.prod_induction f (M.Live t r) (fun _ _ ↦ Live.mul) live_one h

lemma live_bind {σ : Type} {P : L → Poly p σ} {f : σ → L → Poly p Var}
    (h : ∀ {l l'}, r l l' → P l = P l') (hf : ∀ x, M.Live t r (f x)) :
    M.Live t r (fun l ↦ bind₁ (fun x ↦ f x l) (P l)) where
  here _ := here_bind _ fun x ↦ (hf x).here _
  control {l l'} hr := by
    rw [h hr]
    apply Uses.congr (P := P l') (f := (M.chart t l).comp (bind₁ fun x ↦ f x l))
      (g := (M.chart t l').comp (bind₁ fun x ↦ f x l')) uses_univ
    intro x _
    simpa using (hf x).control hr

lemma Valid.live_coord (h : M.Valid) (ho : o ∈ M.active t) :
    M.Live t r (M.coord t false o) where
  here _ := by rwa [Here, h.lower.chart_coord, uses_X]
  control _ := by rw [h.lower.chart_coord, h.lower.chart_coord]

lemma Good.delta_live (h : M.Good R) (o : Var) :
    M.Live (M.port o).cut (R (M.port o).cut) (M.delta o) :=
  ⟨h.here o, h.control o⟩

lemma Good.mono (h : M.Good R) {R' : ℝ → L → L → Prop}
    (hle : ∀ {t l l'}, R' t l l' → R t l l') : M.Good R' :=
  ⟨h.toValid, fun o _ _ hr ↦ h.control o (hle hr)⟩

lemma Valid.good_false (h : M.Valid) : M.Good (fun _ _ _ ↦ False) :=
  ⟨h, fun _ _ _ hr ↦ hr.elim⟩

lemma coord_eq_of_ne (ht : t ≠ (M.port o).cut) (b b' : Bool) :
    M.coord t b o = M.coord t b' o := by
  funext l
  rw [coord, coord, Port.shifted_eq ht b b']

lemma power_eq : M.power o = M.row o + M.delta o := rfl

lemma Good.live_cut (h : M.Good R) (ho : o ∈ M.dom) :
    M.Live (M.port o).cut (R (M.port o).cut) (M.row o) ∧
    M.Live (M.port o).cut (R (M.port o).cut) (M.power o) := by
  have ha : o ∈ M.active (M.port o).cut := ⟨ho,(h.good o ho).active⟩
  have hc := h.toValid.live_coord (r := R (M.port o).cut) ha
  have hd := h.delta_live o
  have hr : M.Live (M.port o).cut (R (M.port o).cut) (M.row o) := by
    by_cases he : (M.port o).shifted (M.port o).cut false
    · have hcp : M.coord (M.port o).cut false o = M.power o := funext fun _ ↦ ite_eq_left he
      rw [hcp,power_eq] at hc
      simpa using hc.sub hd
    · have hcr : M.coord (M.port o).cut false o = M.row o := funext fun _ ↦ ite_eq_right he
      exact hcr ▸ hc
  exact ⟨hr, hr.add hd⟩

lemma Good.live_coord (h : M.Good R) (ho : o ∈ M.active t) (b : Bool) :
    M.Live t (R t) (M.coord t b o) := by
  by_cases ht : t = (M.port o).cut
  · subst t
    by_cases he : (M.port o).shifted (M.port o).cut b
    · have hcp : M.coord (M.port o).cut b o = M.power o := funext fun _ ↦ ite_eq_left he
      rw [hcp]; exact (h.live_cut ho.1).2
    · have hcr : M.coord (M.port o).cut b o = M.row o := funext fun _ ↦ ite_eq_right he
      rw [hcr]; exact (h.live_cut ho.1).1
  · rw [coord_eq_of_ne ht b false]
    exact h.toValid.live_coord ho

lemma Good.live_fromSide (h : M.Good R) {Q : L → Poly p Var}
    (hu : ∀ l, Uses (Q l) (M.active t))
    (hc : ∀ {l l'}, R t l l' → Q l = Q l') :
    M.Live t (R t) (fun l ↦ M.fromSide t b l (Q l)) where
  here l := here_bind_on (hu l) fun _ ha ↦ (h.live_coord ha b).here l
  control {l l'} hr := by
    rw [hc hr]
    apply Uses.congr (f := (M.chart t l).comp (M.fromSide t b l))
      (g := (M.chart t l').comp (M.fromSide t b l')) (hu l')
    intro x hx
    simpa using (h.live_coord hx b).control hr

lemma Valid.chartSide_uses (h : M.Valid) (hh : M.Here t l P) :
    Uses (M.chartSide t b l P) (M.active t) := by
  let f := (M.chart t l).comp (M.fromSide t b l)
  let g := (M.chartSide t b l).comp (M.fromChart t l)
  have ht : Triangular (fun o ↦ (M.port o).level) f :=
    h.lower.triangular_inv.comp h.lower.triangular
  have hi : Function.LeftInverse g f := by
    intro Q
    simp only [g,f,AlgHom.comp_apply,h.lower.from_chart,h.lower.chartSide_from]
  rw [← h.lower.from_chart (t := t) (l := l) P]
  exact Uses.map (f := g) hh (ht.uses_inv hi fun x hx ↦ by
    dsimp only [f]
    rw [AlgHom.comp_apply, fromSide_X]
    exact (h.good_false.live_coord hx b).here l)

lemma Valid.here_iff_side (h : M.Valid) (b : Bool) :
    M.Here t l P ↔ Uses (M.chartSide t b l P) (M.active t) := by
  refine ⟨h.chartSide_uses, fun hh ↦ ?_⟩
  rw [← h.lower.from_chartSide (t := t) (b := b) (l := l) P]
  exact here_bind_on hh fun _ hx ↦ (h.good_false.live_coord hx b).here l

lemma Good.side_eq (h : M.Good R) (b : Bool) {l' : L} (hr : R t l l')
    {P Q : Poly p Var} :
    M.chart t l P = M.chart t l' Q ↔ M.chartSide t b l P = M.chartSide t b l' Q := by
  have he : (M.chart t l).comp (M.fromSide t b l) =
      (M.chart t l').comp (M.fromSide t b l') := by
    apply MvPolynomial.algHom_ext
    intro o
    simp only [AlgHom.comp_apply, fromSide_X]
    by_cases ha : o ∈ M.active t
    · exact (h.live_coord ha b).control hr
    have hco : M.coord t b o = M.coord t false o := by
      by_cases ht : t = (M.port o).cut
      · subst t
        have ho : o ∉ M.dom := fun ho ↦ ha ⟨ho,(h.good o ho).active⟩
        funext _
        rw [coord_outside ho, coord_outside ho]
      · exact coord_eq_of_ne ht b false
    rw [hco,h.toValid.lower.chart_coord,h.toValid.lower.chart_coord]
  have hi := h.toValid.lower
  have hinj : Function.Injective ((M.chart t l).comp (M.fromSide t b l)) :=
    (hi.triangular_inv.comp hi.triangular).injective
  rw [← hinj.eq_iff (a := M.chartSide t b l P)]
  conv_rhs => rhs; rw [he]
  simp only [AlgHom.comp_apply,hi.from_chartSide]

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
