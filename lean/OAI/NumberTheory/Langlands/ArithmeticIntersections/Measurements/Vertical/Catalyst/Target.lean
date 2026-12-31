module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Fence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available

/-!
# Final catalyst expression priced in an arbitrary kit
One sums a ready menu directly to avoid chart obligations on partial sums.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

namespace Catalyst

open Oscillator Literal Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {x : Book N} {u : Set L}

section

private def On (P : Probe c.D.data L) (K : Kit c.s p N L) (x : Book N) (u : Set L)
    (b : ℝ) (v : Waves c.s p L) :=
  ∃ w, Available c P K ⟨x,b,w⟩ ∧ ∀ l ∈ u, w l = v l

variable {b b' : ℝ} {v v' : Waves c.s p L}

private theorem On.of_stock (hk : K.Good) (h : ⟨x,b,v⟩ ∈ K.stock) :
    On P K x u b v :=
  ⟨_, Available.of_mem hk h, fun _ _ ↦ rfl⟩

variable [Process] [Helpers]

private theorem On.mul (h : On P K x u b v) (h' : On P K x u b' v') :
    On P K x u (b+b') (v*v') := by
  obtain ⟨w,g,e⟩ := h
  obtain ⟨w',g',e'⟩ := h'
  exact ⟨_, g.mul g', fun l hl ↦ by simp [e l hl,e' l hl]⟩

private theorem On.lower (h : On P K x u b v) (he : b' ≤ b) :
    On P K x u b' v := by
  obtain ⟨w,g,e⟩ := h
  exact ⟨_, g.lower he, e⟩

private theorem sum_on {I : Type} [Fintype I] (hk : K.Good)
    (held : Offer.record x u ∈ K.stock) (f : I → Waves c.s p L) (hf : ∀ i, On P K x u b (f i))
    (hv : Proper K.osc v)
    (in_ : ∀ l ∈ u, ∀ᶠ j in c.s.U, ∑ i, f i l j = v l j)
    (out : ∀ l ∉ u, ∀ᶠ j in c.s.U, 0 = v l j) :
    Available c P K ⟨x,b,v⟩ := by
  choose w g e using hf
  let U : Waves c.s p L := fun l _ ↦ bit u l
  have hU : Available c P K ⟨x,0,U⟩ := Available.of_mem hk held
  let A : Tray c.s p L := ⟨Option I, (·.elim 0 fun _ ↦ b), (·.elim 1 fun i ↦ U * w i)⟩
  have r : ReadyTray c P K x A := by
    refine ⟨hk, ?_⟩
    rintro (_ | i)
    · exact Available.one hk
    · have t := hU.mul (g i)
      rw [zero_add] at t
      exact t
  have m : A.Makes c.frame b (∑ i, U * w i) :=
    Tray.makes_sum fun i _ ↦ Tray.makes_item (A := A) (some i)
  refine r.makes (Tray.makes_item (A := A) none) hv (m.congr fun l ↦ ?_)
  by_cases hl : l ∈ u
  · filter_upwards [in_ l hl] with j hj
    simp [U,bit,hl, fun i ↦ e i l hl, hj]
  · filter_upwards [out l hl] with j hj
    simp [U,bit,hl,← hj]

variable {R : Radix} {h q : ℚ≥0} {D V : Pieces → Signal p L}
    {f g z : ℝ}

private theorem bead_on (hk : K.Good) (a : Bool)
    (ha : Available c P K (Offer.step c.frame x (bit u * sum2 D a) b h))
    (hp : parts c R h D V x f z ⊆ K.stock)
    (j : R.Digit) :
    On P K x u (R.old j * (h*b) + f) (fun l i ↦
      R.bead (c.frame.len h i) j (sum2 D a l) (sum2 V a l)) := by
  have hc : On P K x u f (crumbs c R h D V (some (a,j))) :=
    On.of_stock hk (hp (.inl ⟨_,rfl⟩))
  have ht : On P K x u (R.old j * (h*b)) (fun l i ↦
      sum2 D a l ^ (R.old j * c.frame.len h i)) := by
    refine ⟨_, Available.pow ha (R.old j), fun l hl ↦ ?_⟩
    funext i
    simp [power, bit, hl, ← pow_mul, Nat.mul_comm]
  exact ht.mul hc

private theorem couple_on (hk : K.Good) (a : Bool)
    (ha : Available c P K (Offer.step c.frame x (bit u * sum2 D a) b h))
    (hp : parts c R h D V x f z ⊆ K.stock)
    (j : R.J) :
    On P K x u (R.count j * (h*b) + (f+f)) (fun l i ↦
      R.couple (c.frame.len h i) j (sum2 D a l) (sum2 V a l)) := by
  rw [Radix.count,Nat.cast_add,add_mul,add_add_add_comm]
  exact (bead_on hk a ha hp _).mul (bead_on hk a ha hp _)

private def piles (c : LocalScene p N) (R : Radix) (h : ℚ≥0)
    (D V : Pieces → Signal p L) (j : R.J) : Waves c.s p L :=
  fun l i ↦ R.term (c.frame.len h i) j
    (sum2 D false l) (sum2 D true l) (sum2 V false l) (sum2 V true l)

omit [Finite L] [Process] [Helpers] in
private theorem block_eq (a : Bool) (l : L) :
    sum2 (V+D) a l = sum2 D a l + sum2 V a l := by
  simp [sum2]; abel

private theorem term_on (hk : K.Good)
    (ha : ∀ a, Available c P K (Offer.step c.frame x (bit u * sum2 D a) b h))
    (hp : parts c R h D V x f z ⊆ K.stock)
    (hh : haul c R h (V+D) x g ⊆ K.stock)
    (j : R.J) :
    On P K x u (R.total j * (h*b) + 5*f + g) (piles c R h D V j) := by
  have head : On P K x u f (crumbs c R h D V none) :=
    On.of_stock hk (hp (.inl ⟨_,rfl⟩))
  have blk : On P K x u g (fun l i ↦ block (c.frame.len h i) j
      (sum2 D false l + sum2 V false l) (sum2 D true l + sum2 V true l)) := by
    simp_rw [← block_eq]
    exact On.of_stock hk (hh ⟨j,rfl⟩)
  exact ((((couple_on hk false (ha _) hp j).mul
      (couple_on hk true (ha _) hp (R.flip j))).mul blk).mul head).lower
      (by rw [Radix.total,Nat.cast_add]; exact le_of_eq (by ring))

variable {η : ℝ}

@[expose] def target (c : LocalScene p N) (x : Book N) (u : Set L)
    (D : Pieces → Signal p L) (b η : ℝ) (q : ℚ≥0) : Offer c.s p N L :=
  Offer.step c.frame x (bit u * (sum2 D false + sum2 D true)) (b - η) q

theorem available_target (hk : K.Good)
    (held : Offer.record x u ∈ K.stock)
    (ha : ∀ a, Available c P K (Offer.step c.frame x (bit u * sum2 D a) b h))
    (hp : parts c R h D V x f z ⊆ K.stock)
    (hh : haul c R h (V+D) x g ⊆ K.stock)
    (hq : 0 < q) (he : q = h*R.length)
    (hl : K.Legal {target c x u D b η q})
    (scores : ∀ j, q*(b-η) ≤ R.total j * (h*b) + 5*f + g)
    (high : q*(b-η) ≤ z) :
    Available c P K (target c x u D b η q) := by
  have mop₀ : On P K x u z (mop c R h D V) := On.of_stock hk (hp (.inr rfl))
  refine sum_on hk held (fun j : Option R.J ↦ j.elim (mop c R h D V) (piles c R h D V)) ?_
    (hl _ rfl) ?_ ?_
  · rintro (_ | j)
    · exact mop₀.lower high
    · exact (term_on hk ha hp hh j).lower (scores j)
  · intro l hlu
    filter_upwards [he.symm ▸ c.frame.len_mul_natCast h R.length] with i hi
    rw [Fintype.sum_option]
    simp [power,mop,piles,Radix.tail,bit,hlu,hi,Nat.mul_comm]
  · intro l hlu
    filter_upwards [c.frame.len_pos hq] with i hi
    simp [power,bit,hlu,hi.ne']

end

/-- Scalar conditions for one component trade. `f`: crumb score;
`g`: ladder of cargo scores; `low`: tail score before taxation. -/
structure Market (z : Plane) (b d s W η ε : ℝ) (q h : ℚ≥0) where
  R : Radix
  n : ℕ
  δ : ℝ
  B : ℝ
  f : ℝ
  g : ℕ → ℝ
  tax : ℝ
  low : ℝ
  length : q = h * R.length
  sale : Sale z W s h δ
  short : Sale z W s (R.r*h) δ
  long : Sale z W s (R.length*h) B
  tax_nonneg : 0 ≤ tax
  transfer : q*(b-η) - low ≤ tax*(R.r*h)
  low_le : low ≤ R.length*h*d-B
  crumb : f ≤ R.r*h*d-δ
  haul : ∀ i ≤ n, g i ≤ h*d-δ
  spacing : ∀ i, g i + tax*h ≤ g (i+1)
  scores : ∀ i j, q*(b-η) ≤ R.total j * (h*b) + 5*f + g i
  spread : R.blocks*(rate z W*h/δ) < n*(ε/2)
  cost : (4*R.m+1) * (rate z W * (R.r*h) / δ) + rate z W * (R.length*h) / B ≤ ε/2

variable {z : Plane} {b d t s W η ε : ℝ} {q h : ℚ≥0} {D : Pieces → Signal p L}

omit [Finite L] in
theorem Present.legal (pr : Present c K t s d W D) : K.Legal {target c x u D b η q} := by
  have l (a) : K.Live t (sum2 D a) := (pr _).live_center.add (pr _).live_center
  exact ((Kit.here_bit u).mul ((l _).add (l _)).isHere).isOpen.legal_step

variable [Nontrivial N] [Process] [Helpers] [GateAPI] [IncrementAPI] [StripAPI]

private theorem Market.field (m : Market z b d s W η ε q h) (a : Apt N)
    (hq : 0 < q) (hd : d ≤ 0)
    (hk : K.Good) (pr : Present c K t s d W D)
    (held : Offer.record (dest a t z) u ∈ K.stock)
    (ha : ∀ j, Available c P K
      (Offer.step c.frame (dest a t z) (bit u * sum2 D j) b h))
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    total c P (K.add {target c (dest a t z) u D b η q}) T ≤
      (total c P K T).shift ε := by
  obtain ⟨A,st⟩ := pr.station hk m.sale.span m.sale.width
  let x := dest a t z
  let C i := cargo c m.R h x (m.g i)
  have hp := st.vehicle.good
  have hf := st.fresh
  obtain ⟨i,_,r,r',l,l',le⟩ := Pad.exists_lease_pair C hp (fun i hi ↦
    charge_haul _ _ a m.sale (hp.kit c) st.wide_pad hd (m.haul i hi)) m.spread
  have g := hp.over hk hf
  have help := charge_parts m.R h a m.short m.long g (P := P)
    (fun j ↦ (st.wide_old j).extend (A.sub_over c K) hk g)
    (fun j ↦ (st.wide_pad j).extend hf.sub_over (hp.kit c) g)
    hd m.crumb m.low_le
  refine Pad.credit hk ht pr.legal st.vehicle hf l l' m.tax_nonneg
    (st.haul_back m.R h hk m.tax_nonneg (m.spacing i)) (help.mono m.cost)
    (parts_forth _ _ m.tax_nonneg _ m.transfer) ?_ (by linarith only [le])
  have hp' := hp.tax m.tax
  have hf' := hf.tax m.tax
  have gt := hp'.over hk hf'
  have sub := (A.tax m.tax).sub_over c K
  have hleg := (C (i+1)).legal_over hk hp' hf' st.vehicle.live
  have pleg : ((A.tax m.tax).over c K).Legal
      (parts c m.R h D A.coords x m.f (q*(b-η))) :=
    legal_parts (V := A.coords) _ _
      (fun _ ↦ ((st.vehicle.live _).add (st.vehicle.live _)).extend sub hk gt)
      (fun _ ↦ (hp'.live_over hk hf' _ (hp'.active _)).add
        (hp'.live_over hk hf' _ (hp'.active _))) _ _
  have final := gt.add (hleg.union pleg)
  exact available_target final (.inl (sub.stock held))
    (fun j ↦ (ha j).extend (sub.trans Kit.sub_add) final)
    (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inr (.inl h))
    hq m.length (pr.legal.extend (sub.trans Kit.sub_add) hk final)
    (m.scores (i+1)) le_rfl

theorem Market.charge (m : Market z b d s W η ε q h) (a : Apt N)
    (hq : 0 < q) (hd : d ≤ 0) (hk : K.Good)
    (pr : Present c K t s d W D)
    (held : Offer.record (dest a t z) u ∈ K.stock)
    (ha : ∀ j, Available c P K
      (Offer.step c.frame (dest a t z) (bit u * sum2 D j) b h)) :
    Charge c P K {target c (dest a t z) u D b η q} ε := by
  refine ⟨hk, pr.legal, ?_⟩
  intro M _ g H hH hs T ht
  rw [Set.image_singleton]
  exact m.field a (u := g ⁻¹' u) hq hd hH (pr.pull hk g hH hs)
    (hs.stock ⟨_,held,rfl⟩)
    (fun j ↦ (ha j).context g hH hs) ht

end Catalyst
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
