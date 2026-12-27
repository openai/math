module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Gluing the literal model at different profiles

Here we compute kernels (including joint local evaluations) via the exact-packet
calculations, and deduce surjectivity whenever there is enough width.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open Filter _root_.CategoryTheory CategoryTheory Limits SharedCat CountCat

namespace Count

variable {σ : Scale}

section
variable {I : ℕ → Type} [∀ n, Finite (I n)]
  {K : Type} [NontriviallyNormedField K] [ProperSpace K]

theorem Near.tight (c : Coords σ) {x : Lists I c K} {h : ℝ} (hx : Near σ h x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in pairs σ I, ∀ j, ‖delta x r j‖ ≤ a * σ.rad r.n h := by
  obtain ⟨y,hy,he⟩ := hx
  filter_upwards [LocalBB.tight c hy ha, (cost_sub_zero_iff_pairs ..).mp he] with r hr he
  rwa [he]

theorem near_iff_pairs (c : Coords σ) {x : Lists I c K} {h : ℝ} :
    Near σ h x ↔ ∀ᶠ r in pairs σ I, ∀ j, ‖delta x r j‖ ≤ σ.rad r.n h := by
  constructor
  · intro hx; simpa using Near.tight c hx zero_lt_one
  · intro hx
    obtain ⟨g,hg,hg'⟩ := pairs_center hx
    exact ⟨center g x, LocalBound.of_exact (hg'.mono fun _ hn _ => hn _ _), cost_sub_center hg x⟩
end

variable {c : Coords σ} {F : Level} {p q r s : Pole} {v : Place F} {h d : ℝ}
  {I : Index} {x : Lists I c}

theorem evalSlot_eq_zero (hp : p.Valid F) (hv : p.down F v ≤ h) (hx : BB σ F p x) :
    app I (evalSlot c F p v h d) (roomRead c F p I x) = 0 ↔
      Near σ (h-d) (localLists F v x) := by
  rw [evalSlot_read hp hv hx, slotRead_eq_zero ((hx.loc v).mono hv)]

theorem in_roomCut_exact (hp : p.Valid F) (hq : q.Valid F) (h : q ≤ p)
    (hx : BB σ F p x) :
    In (roomRead c F p I x) (roomCut c F p q) ↔
    ∀ᶠ r in pairs σ I, ∀ j, Exact σ F q r.n (delta x r j) := by
  rw [in_roomCut hp hq h hx, near_bb_iff_exact c hq]

theorem in_roomCut_near (hp : p.Valid F) (hq : q.Valid F) (h : q ≤ p)
    (hx : BB σ F p x) :
    In (roomRead c F p I x) (roomCut c F p q) ↔
      ∀ v, Near σ (q.down F v) (localLists F v x) := by
  rw [in_roomCut_exact hp hq h hx, hx.exact_iff hq]
  exact forall_congr' fun v => (near_iff_pairs c).symm

theorem in_pinScore (hp : p.Valid F) (hq : q.Valid F) (h : 0 < q)
    (hx : BB σ F p x) (t : ℝ) :
    In (roomRead c F p I x) ((pinScore c F p q).level t) ↔
    ∀ᶠ r in pairs σ I, ∀ j, Exact σ F (p - t⁺ • q) r.n (delta x r j) := by
  rw [pinScore_level hp hq h]
  exact in_roomCut_exact hp (hp.sub (hq.smul _)) (depress_le p h.le t) hx

theorem roomCut_inf (hp : p.Valid F) (hq : q.Valid F) (hr : r.Valid F)
    (h : q ≤ p) (k : r ≤ p) :
    roomCut c F p q ⊓ roomCut c F p r = roomCut c F p (q ⊓ r) := by
  apply eq_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  rw [in_inf,in_roomCut_exact hp hq h hx,in_roomCut_exact hp hr k hx,
    in_roomCut_exact hp (hq.inf hr) (inf_le_left.trans h) hx, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ =>
    ⟨fun ⟨a,b⟩ j => (a j).inf (b j), fun a =>
      ⟨fun j => (a j).mono inf_le_left, fun j => (a j).mono inf_le_right⟩⟩)

theorem pull_roomCut (hp : p.Valid F) (hq : q.Valid F) (hr : r.Valid F)
    (h : q ≤ p) (k : r ≤ p) :
    (roomCut c F p r).pull (roomIncl c F q p) = roomCut c F q (q ⊓ r) := by
  apply eq_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hq x
  rw [in_pull,roomIncl_read hq hp h hx,in_roomCut_exact hp hr k (hx.mono h),
    in_roomCut_exact hq (hq.inf hr) inf_le_left hx]
  exact eventually_congr ((BB.pairs_exact c hx hq).mono fun _ a =>
    ⟨fun b j => (a j).inf (b j), fun b j => (b j).mono inf_le_right⟩)

/-- Joint local evaluation kernel. -/
theorem iInf_kernel_evalSlot {h d : Place F → ℝ} (u : Set (Place F))
    (hp : p.Valid F) (hq : q.Valid F) (hqp : q ≤ p)
    (hv : ∀ v ∈ u, p.down F v ≤ h v)
    (he : ∀ v ∈ u, q.down F v = min (p.down F v) (h v - d v))
    (ho : ∀ v ∉ u, q.down F v = p.down F v) :
    (⨅ v ∈ u, kernelSubobject (evalSlot c F p v (h v) (d v))) = roomCut c F p q := by
  apply eq_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  rw [in_roomCut_near hp hq hqp hx]
  simp only [in_iInf, in_kernel]
  constructor
  · intro hz v
    have hp' := Near.of_bound (hx.loc v)
    by_cases hm : v ∈ u
    · have he' := (evalSlot_eq_zero hp (hv v hm) hx).mp (hz v hm)
      rw [he v hm]
      rcases min_choice (p.down F v) (h v - d v) with h|h <;> rwa [h]
    · rwa [ho v hm]
  · intro hz v hm
    rw [evalSlot_eq_zero hp (hv v hm) hx]
    exact (hz v).mono ((he v hm).trans_le (min_le_right ..))

/-- Single local evaluation kernel; e is the actual depression. -/
theorem kernel_evalSlot (hp : p.Valid F) (hv : p.down F v ≤ h) {e : ℝ}
    (he : (p.down F v - (h-d))⁺ = e) :
    kernelSubobject (evalSlot c F p v h d) =
      roomCut c F p (p - e • (Cell.place F v).pole) := by
  subst e
  rw [← iInf_kernel_evalSlot (h := fun _ => h) (d := fun _ => d) {v} hp
    (hp.sub ((Pole.Valid.place F v).smul _)) (depress_le p (Cell.pole_nonneg _) _)]
  · simp
  · simpa
  · intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [Pole.down_sub, Pole.down_smul, Pole.down_place, _root_.ite_eq_left rfl, mul_one,
      posPart_def]
    rcases le_total (p.down F w) (h-d) with h'|h'
    · rw [min_eq_left h', max_eq_right (sub_nonpos.mpr h'), sub_zero]
    · rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h'), sub_sub_cancel]
  · intro w hw
    rw [Pole.down_sub, Pole.down_smul, Pole.down_place,
      _root_.ite_eq_right (mt Set.mem_singleton_iff.mpr hw), mul_zero, sub_zero]

theorem size_kernel_evalSlot (hp : p.Valid F) (hv : p.down F v ≤ h) (d : ℝ) :
    size (kernelSubobject (evalSlot c F p v h d)) =
      c.volume * F.degree * (p.width - (p.down F v - (h-d))⁺ * F.mass v)⁺ := by
  rw [kernel_evalSlot hp hv rfl,
    size_roomCut hp (hp.sub ((Pole.Valid.place F v).smul _))
      (depress_le p (Cell.pole_nonneg _) _),
    Pole.width_sub, Pole.width_smul, Cell.width_pole]
  rfl

theorem rk_evalSlot (hp : p.Valid F) (hv : p.down F v ≤ h) (d : ℝ) :
    rk (evalSlot c F p v h d) =
      c.volume * F.degree * min p.width⁺ ((p.down F v - (h-d))⁺ * F.mass v) := by
  have ident (a b : ℝ) (hb : 0 ≤ b) : min a⁺ b = a⁺ - (a-b)⁺ := by
    rcases le_total a b with h|h
    · rw [posPart_of_nonpos (sub_nonpos.mpr h), sub_zero,
        min_eq_left (show a⁺ ≤ b from max_le h hb)]
    · rw [posPart_of_nonneg (sub_nonneg.mpr h), posPart_of_nonneg (hb.trans h),
        min_eq_right h, sub_sub_cancel]
  rw [ident _ _ (mul_nonneg (posPart_nonneg _) (F.mass_pos _).le), mul_sub,
    ← len_room, ← size_kernel_add_rk (evalSlot c F p v h d),
    size_kernel_evalSlot hp hv, add_sub_cancel_left]

theorem mono_evalSlot (hp : p.Valid F) (hv : p.down F v ≤ h)
    (hw : p.width ≤ (p.down F v - (h-d))⁺ * F.mass v) :
    Mono (evalSlot c F p v h d) := by
  apply mono_of_len_le_rk
  rw [len_room, rk_evalSlot hp hv, min_eq_left (show p.width⁺ ≤ _ from
    max_le hw (mul_nonneg (posPart_nonneg _) (F.mass_pos _).le))]

/-- At actual top, local evaluation has full rank. -/
theorem rk_evalSlot_at (hp : p.Valid F) (v : Place F) (d : ℝ) :
    rk (evalSlot c F p v (p.down F v) d) =
      min (len (room c F p)) (len (slot c F v (p.down F v) d)) := by
  rw [rk_evalSlot hp le_rfl, sub_sub_cancel, mul_min_of_nonneg _ _
    (mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)), len_room, len_slot]
  have : (F.degree : ℝ) * F.mass v = v.localDegree := by
    rw [Level.mass, mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')]
  rw [← this]
  ring_nf

theorem epi_evalSlot_at (hp : p.Valid F)
    (hw : d⁺ * F.mass v ≤ p.width⁺) :
    Epi (evalSlot c F p v (p.down F v) d) := by
  apply epi_of_len_le_rk
  rw [rk_evalSlot hp le_rfl, sub_sub_cancel, min_eq_right hw, len_slot]
  have : (F.degree : ℝ) * F.mass v = v.localDegree := by
    rw [Level.mass, mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')]
  rw [← this]
  exact le_of_eq (by ring)

theorem isIso_evalSlot_at (hp : p.Valid F)
    (hw : d⁺ * F.mass v = p.width⁺) :
    IsIso (evalSlot c F p v (p.down F v) d) := by
  have hm := mono_evalSlot (c := c) (v := v) (d := d) hp le_rfl (by
    rw [sub_sub_cancel,hw]; exact le_posPart _)
  have he := epi_evalSlot_at (c := c) hp hw.le
  exact isIso_of_mono_of_epi _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
