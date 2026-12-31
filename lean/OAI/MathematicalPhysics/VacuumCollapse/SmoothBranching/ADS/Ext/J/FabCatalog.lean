module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FabSoloRestore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets

/-!
# Junction wave catalogs

ADS (jfabric, jbelt, janchor).
This is the interface of the arithmetic/placement part of the
construction. For any pilot at a valid stage we can manufacture an
album of any of the four kinds. Besides meeting the general catalog
rules, it has extra optical, bond and wavefront geometry; its detuning
is prescribed in terms of its nominal amplitudes. And the reserve and
Tanner layouts give the coverage needed for detection (even after insertion
into a larger album).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

open Det

namespace Album

/-- Persistent properties of the album, including geometry at nominal levels. -/
structure Master (a : Album) (s : Stage) (t : ℝ) : Prop where
  valid : a.Valid s
  wheel (u) : Ray.Wheel s a.toBook u
  pairs : a.Pairs s t
  fresh (i) : Fresh s (a.note s i)
  gap_pos (i) : 0 < (a.coupon s i).Gap s
  discrepancy (i) :
    Price (s.fy (3*s.e)) ((a.coupon s i).Gap s - mon (s.pole (a.weight i)))
  reserveWF : a.ReserveWF s
  tannerWF : a.TannerWF s

/-- Properties at insertion time. -/
structure Issue (a : Album) (s : Stage) (t : ℝ) (G : Rest) (team : Team) : Prop where
  master : a.Master s t
  only : a.Only team
  bias (i) :
    Price (s.fy 0.03 + 2 * s.amplitude (a.weight i))
      ((s.keys G).bias (a.note s i) + (a.coupon s i).m₀ s * a.power (a.bond i))

variable [Stencil] [Chime]

def Reserved (a : Album) (s : Stage) (t : ℝ) : Prop :=
  ∀ {b : Album} (e : InAlbum a b), b.Master s t → e.Respects → e.Full .reserve →
    ∃ r, ReserveLayout b.toBook s t r

def Tanned (a : Album) (s : Stage) (t : ℝ) : Prop :=
  ∀ {b : Album} (e : InAlbum a b), b.Master s t → e.Respects → e.Full .tanner →
    b.Quarters ∧ ∃ k : b.Net, ∃ r, k.Valid s ∧ TannerLayout b s k r

end Album

class CatalogMaker [Request] [Design] [Forecast] [Stencil] [Chime] : Prop where
  solo [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∀ {u : Team}, u = .soloR ∨ u = .soloT →
    ∃ a : Album, a.Issue s t G u ∧ ∃ F, a.Restores s u F
  reserve [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∃ a : Album, a.Issue s t G .reserve ∧ a.Reserved s t
  tanner [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∃ a : Album, a.Issue s t G .tanner ∧ a.Tanned s t

/-! ## Stability -/

namespace Ray

variable {s : Stage} {a b : Book} {u : Team}

omit [Zoom] [Request] [Design] [Forecast] in
private theorem unpush {A B : Type} (f : A → B) (m : Ink B)
    (h : ∀ i ∈ m, i.2 ∈ Set.range f) : ∃ n : Ink A, n.push f = m := by
  induction m using Multiset.induction with
  | empty => exact ⟨0, rfl⟩
  | cons j m ih =>
    obtain ⟨v, j⟩ := j
    obtain ⟨i, rfl⟩ := h (v, j) (Multiset.mem_cons_self _ _)
    obtain ⟨n, rfl⟩ := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
    exact ⟨(v, i) ::ₘ n, by rw [Ink.push_cons]⟩

theorem Wheel.push (h : Wheel s a u)
    (f : a.Wave → b.Wave) (hfreq : ∀ i, b.freq (f i) = a.freq i)
    (ht : ∀ i, b.team (f i) = a.team i)
    (hall : ∀ i, b.team i = u → i ∈ Set.range f) :
    Wheel s b u := by
  have back {y z j k} (hit : Hit s b u y z j k) : Hit s a u y z j k := by
    refine { hit with witness := ?_ }
    obtain ⟨m, hc, hl, hu, i, hi, hp, he⟩ := hit.witness
    obtain ⟨n, rfl⟩ := unpush f m (fun w hw => hall _ (hu w hw))
    rw [Ink.card_push] at hc
    have mem {w} (hw : w ∈ n) : (w.1, f w.2) ∈ n.push f :=
      (Ink.mem_push f).mpr ⟨_, hw, rfl⟩
    refine ⟨n, hc, ?_, ?_, i, hi, hp, ?_⟩
    · intro w hw v hv
      simpa only [Book.pitch, Book.lab, hfreq] using hl _ (mem hw) _ (mem hv)
    · intro w hw
      rw [← ht]; exact hu _ (mem hw)
    · simpa only [Book.charge, Word.word_push, Word.push_dot, hfreq] using he
  exact ⟨fun h₁ => h.slope (back h₁),
    fun h₁ h₂ => h.pair (back h₁) (back h₂)⟩

theorem Wheel.append (ha : Wheel s a u) (hb : Wheel s b u)
    (hd : ∀ i j, a.team i ≠ b.team j) :
    Wheel s (a.append b) u := by
  by_cases h : ∃ i, a.team i = u
  · obtain ⟨i, rfl⟩ := h
    apply ha.push Sum.inl (fun _ => rfl) (fun _ => rfl)
    rintro (j|j) hj
    · exact ⟨_, rfl⟩
    · exact (hd i j hj.symm).elim
  · apply hb.push Sum.inr (fun _ => rfl) (fun _ => rfl)
    rintro (i|i) hi
    · exact (h ⟨i, hi⟩).elim
    · exact ⟨_, rfl⟩

theorem Wheel.vacant (h : ∀ i, a.team i ≠ u) : Wheel s a u := by
  have absurd {y z j k} (hit : Hit s a u y z j k) : False := by
    obtain ⟨m, _, _, hu, _, _, _, he⟩ := hit.witness
    apply hit.hard
    induction m using Multiset.induction with
    | empty => simp [he, Book.charge]
    | cons i m => exact (h _ (hu i (by simp))).elim
  exact ⟨fun hh => (absurd hh).elim, fun hh => (absurd hh).elim⟩

end Ray

namespace Book

variable {s : Stage} {a b : Book}

theorem ReserveWF.append (ha : a.ReserveWF s) (hb : b.ReserveWF s)
    (hd : ∀ i j, a.team i ≠ b.team j) :
    (a.append b).ReserveWF s := by
  have clash {i j} (hi : a.weight i = .resHi) (hj : b.weight j = .resHi) : False :=
    hd i j (congrArg Weight.team (hi.trans hj.symm))
  constructor
  · rintro (i|i)
    · exact ha.small i
    · exact hb.small i
  · rintro (i|i)
    · exact ha.high i
    · exact hb.high i
  · rintro (i|i) (j|j) hi hj
    · exact ha.pair i j hi hj
    · exact (clash (i := i) (j := j) hi hj).elim
    · exact (clash (i := j) (j := i) hj hi).elim
    · exact hb.pair i j hi hj

theorem TannerWF.append (ha : a.TannerWF s) (hb : b.TannerWF s) :
    (a.append b).TannerWF s := by
  rintro (p|p)
  · obtain ⟨y, N, σ, h, f, e⟩ := ha p
    let k : InBook a (a.append b) :=
      ⟨.inl, .inl, .inl⟩
    exact ⟨y, N, σ.push k, h.push k, f, e⟩
  · obtain ⟨y, N, σ, h, f, e⟩ := hb p
    let k : InBook b (a.append b) :=
      ⟨.inr, .inr, .inr⟩
    exact ⟨y, N, σ.push k, h.push k, f, e⟩

/-- The coupon is the reed pair sorted by charge. -/
private theorem coupon_eq_if (i : a.Wave) :
    a.coupon s i =
      if (a.reed s i).q < (a.reed s (a.bond i)).q then
        (a.reed s i, a.reed s (a.bond i))
      else (a.reed s (a.bond i), a.reed s i) := by
  simp only [coupon, pair]
  split <;> rfl

end Book

theorem Album.Master.append {a b : Album} {s : Stage} {t : ℝ}
    (ha : a.Master s t) (hb : b.Master s t)
    (hd : ∀ i j, a.team i ≠ b.team j)
    (hv : (a.append b).Valid s) : (a.append b).Master s t := by
  have l (i) : (a.append b).coupon s (Sum.inl i) = a.coupon s i := by
    erw [Book.coupon_eq_if, Book.coupon_eq_if]
    rfl
  have r (i) : (a.append b).coupon s (Sum.inr i) = b.coupon s i := by
    erw [Book.coupon_eq_if, Book.coupon_eq_if]
    rfl
  refine ⟨hv, fun u => (ha.wheel u).append (hb.wheel u) hd, ?_, ?_, ?_, ?_,
    ha.reserveWF.append hb.reserveWF hd, ha.tannerWF.append hb.tannerWF⟩
  · rintro (i|i)
    · rw [l]; exact ha.pairs i
    · rw [r]; exact hb.pairs i
  · rintro (i|i)
    · exact ha.fresh i
    · exact hb.fresh i
  · rintro (i|i)
    · rw [l]; exact ha.gap_pos i
    · rw [r]; exact hb.gap_pos i
  · rintro (i|i)
    · rw [l]; exact ha.discrepancy i
    · rw [r]; exact hb.discrepancy i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
