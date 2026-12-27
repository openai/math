module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Audit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.KernelScore

/-!
# Graph networks

Coefficient tapes and labelled audit for a finite section of a graph. The
graph is used both as an energy meter (`spend`) and as a holomorphic
interpolation space (`desk`), in different arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι}

/-- Bounded graph entries. -/
def Mild (g : Note.Graph ι) : Prop := ∃ C : ℝ, ∀ i n j m, ‖g i n j m‖ ≤ C

theorem mild {g : Note.Graph ι} (P : Pane H g) : Mild g := P.bounded

variable [Fintype ι]
variable {e : Env} {A P Q : Slot} [Live A]

abbrev Run.lab (L : Run e) (ι : Type) [Fintype ι] : Slot :=
  tag ι * L.slot

variable (g : Note.Graph ι) (L M : Run e)

/-- Rectangular graph section, L negative to M non-negative. -/
def grid : Test ι L.slot M.slot :=
  fun _ => Matrix.of fun i j => g i.1 i.2 j.1 j.2

@[simp] theorem grid_entry (n) (i j) : grid g L M n i j = g i.1 i.2 j.1 j.2 := rfl


theorem play_grid (n v i k) :
    play (grid g L M) n v (i,k) =
      ∑ j, ∑ l : Fin (L n), g i k j l * v (j,l) :=
  Fintype.sum_prod_type _

/-- Read all coefficients (negative and nonnegative) at a hole. -/
def ear (i : ι) : Op (L.slot + M.slot) (L.lab ι) :=
  rows (take i) (take i ◆ grid g L M)

@[simp] theorem ear_neg (i : ι) :
    fst _ _ _ ◆ ear g L M i = take i := fst_rows ..

@[simp] theorem ear_pos (i : ι) :
    snd _ _ _ ◆ ear g L M i = take i ◆ grid g L M := snd_rows ..

@[simp] theorem play_ear_neg (i : ι) (n v j) :
    play (ear g L M i) n v (.inl j) = v (i,j) := by rw [ear,play_rows_l,play_take]

@[simp] theorem play_ear_pos (i : ι) (n v j) :
    play (ear g L M i) n v (.inr j) = play (grid g L M) n v (i,j) := by rw [ear,play_rows_r,play_mm,play_take]

variable [Nonempty ι]

/-- Negative inputs satisfying both lattice constraints. -/
def desk (x : ι → Cloud e A) : Cell e A (L.lab ι) :=
  (pack L.slot x).cut (air (grid g L M)) (pack M.slot x)

/-- Corresponding sum, used in echo constraints. -/
def coil (x : ι → Cloud e A) : Cell e A (M.lab ι) :=
  (pack L.slot x).extend (air (grid g L M)) (pack M.slot x)

/-- Raw finite-section cost (energy uses a supremum and factor 2π). -/
def spend (x : ι → Cloud e A) :=
  audit (grid g L M) x x


variable {g L M} {x y : ι → Cloud e A}

namespace Mild
variable (h : Mild g)
include h

theorem cheap : e.Cost (grid g L M) 0 := by
  obtain ⟨C,hC⟩ := h
  exact cost_entries (.const C) (Eventually.of_forall fun _ i j => hC ..)

theorem ok : e.Tame (grid g L M) := h.cheap.tame

theorem cheap_ear (i : ι) : e.Cost (ear g L M i) 0 := by
  apply Place.Cost.rows (cost_take i)
  simpa using (cost_take i).mm (h.cheap (L:=L) (M:=M))

theorem desk_le : desk g L M x ≤ pack L.slot x := cut_le (admits h.ok) ..

theorem le_coil : pack M.slot x ≤ coil g L M x := le_extend (admits h.ok) ..

theorem desk_mono (hle : ∀ i, x i ≤ y i) : desk g L M x ≤ desk g L M y :=
  cut_mono (admits h.ok) (pack_mono hle) (pack_mono hle)

theorem gives (i : ι) :
    Send (desk g L M x) (ear g L M i) (batch _ (x i)) :=
  (duo_batch _).feed.mpr
    ⟨(packed.gives i).narrow h.desk_le, (Send.cut h.ok ..).mm (packed.gives i)⟩


theorem sends [Live P] [Span e P] {U : Cell e A P} {f} :
    Send U f (desk g L M x) ↔
      ∀ i, Send U (ear g L M i ◆ f) (batch _ (x i)) := by
  rw [desk, send_cut h.ok,send_into,send_into, ← forall_and]
  exact forall_congr' fun i => by rw [ear,rows_mm,mm_assoc,(duo_batch _).feed]

theorem le_desk {U} :
    U ≤ desk g L M x ↔ ∀ i, Send U (ear g L M i) (batch _ (x i)) := by
  rw [← send_one,h.sends]; simp only [mm_one]

theorem desk_shift (s) :
    desk g L M (fun i => shift s (x i)) = shift s (desk g L M x) := by
  rw [desk,pack_shift,pack_shift,cut_shift (admits h.ok),desk]

theorem desk_const (o : Cloud e A) : desk g L M (fun _ => o) = batch _ o := by
  rw [desk,pack_const,pack_const]
  exact (Send.batchFree h.cheap o).carry.cut_eq

theorem add_coil :
    Send (pack L.slot x) (grid g L M) (coil g L M x) :=
  .extend h.ok ..

theorem desk_upper {r} (hu : ∀ i, x i ≤ shift r 0) :
    desk g L M x ≤ shift r 0 := by
  apply (h.desk_mono hu).trans
  rw [h.desk_const,batch_shift,batch_zero]

theorem coil_lower {r} (hl : ∀ i, shift r 0 ≤ x i) :
    shift r 0 ≤ coil g L M x := by
  apply le_trans _ h.le_coil
  apply le_trans _ (pack_mono hl)
  rw [pack_const,batch_shift,batch_zero]


theorem spend_cash :
    spend g L M x = (∑ i, L.w * vol (x i)) - cash (desk g L M x) := by
  rw [spend,audit,bill_cut (admits h.ok),cash_pack,desk]

theorem spend_nonneg : 0 ≤ spend g L M x := audit_nonneg h.ok

theorem spend_const (o : Cloud e A) : spend g L M (fun _ => o) = 0 :=
  audit_const h.cheap _

theorem spend_shift (s) :
    spend g L M (fun i => shift s (x i)) = spend g L M x :=
  audit_shift h.ok _

theorem spend_continuous : Continuous (spend g L M : (ι → Cloud e A) → _) := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht : ∀ i, Tendsto (fun y : ι → Cloud e A => y i) (𝓝 x) (𝓝 (x i)) :=
    tendsto_pi_nhds.mp tendsto_id
  exact tendsto_audit h.ok ht ht

/-- Tightening estimate by individual-hole constraint costs. -/
theorem spend_tighten :
    spend g L M y - spend g L M x ≤ ∑ i,
      (L.w * (vol (y i) - vol (x i)) +
        bill (desk g L M x) (air (ear g L M i)) (batch _ (y i))) := by
  obtain ⟨T,hT,hc,hb⟩ := shrink_send (desk g L M x) (fun i => (h.cheap_ear (M:=M) i).tame)
    (fun i => batch _ (y i))
  rw [h.spend_cash,h.spend_cash,Finset.sum_add_distrib]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linear_combination hb + cash_mono (h.le_desk.mpr hc)

end Mild


variable {κ : Type} [Fintype κ] [Nonempty κ]

omit [Nonempty ι] [Nonempty κ] in
/-- Reading with mixers at selected holes. -/
theorem grid_probe (u v : κ → ι)
    (a : κ → Op L.slot P) (b : κ → Op Q M.slot)
    (n) (i j : κ) (k l) :
    probe u v a b (grid g L M) n (j,k) (i,l) =
      through (L:=M n) (M:=L n) (b j n k) g (v j) (u i) (fun s => a i n s l) :=
  probe_entry ..

theorem Mild.slice (h : Mild g) [Live P] [Span e P] [Live Q] [Span e Q]
    (u v : κ → ι)
    {a : κ → Op L.slot P} {b : κ → Op Q M.slot}
    (ha : ∀ i, e.Cost (a i) 0) (hb : ∀ j, e.Cost (b j) 0)
    {f : Test κ P Q}
    (he : ∀ᶠ n in e.u, ∀ i j k l, f n (j,k) (i,l) =
      through (L:=M n) (M:=L n) (b j n k) g (v j) (u i) (fun s => a i n s l)) :
    audit f (x ∘ u) (x ∘ v) ≤ spend g L M x := by
  rw [audit_alike (cost_probe u v ha hb h.cheap).tame ?_]
  · exact audit_probe u v ha hb h.ok
  · filter_upwards [he] with n hn
    ext ⟨j,k⟩ ⟨i,l⟩ : 2
    rw [hn,grid_probe]


namespace Run
variable (L M)

/-- Mode identity (restricted). -/
def bridge : Op M.slot L.slot :=
  fun _ => Matrix.of fun j i => if j.1 = i.1 then 1 else 0

@[simp] theorem bridge_entry (n j i) :
    bridge L M n j i = if j.1 = i.1 then 1 else 0 := rfl

theorem cost_bridge : e.Cost (bridge L M) 0 := by
  apply cost_entries (.const 1)
  exact Eventually.of_forall fun _ _ _ => by rw [bridge_entry]; split <;> simp

end Run

/-- Sections restrict monotonically (even without injectivity). -/
theorem Mild.restrict (h : Mild g)
    (u : κ → ι) {g' : Note.Graph κ} (he : ∀ i k j l, g' i k j l = g (u i) k (u j) l)
    {L' M' : Run e} (hl : ∀ᶠ n in e.u, L' n ≤ L n) (hm : ∀ᶠ n in e.u, M' n ≤ M n) :
    spend g' L' M' (x ∘ u) ≤ spend g L M x := by
  refine h.slice u u (fun _ => L'.cost_bridge L) (fun _ => M.cost_bridge M') ?_
  filter_upwards [hl,hm] with n hl hm i j k l
  rw [grid_entry,he,through,Finset.sum_eq_single (k.castLE hm)]
  · rw [Finset.sum_eq_single (l.castLE hl)]
    · simp
    · intro r _ hr; rw [Run.bridge_entry, _root_.ite_eq_right (show r.val ≠ l.val from fun he => hr (Fin.ext he)),mul_zero]
    · simp
  · intro r _ hr; rw [Run.bridge_entry, _root_.ite_eq_right (fun he => hr (Fin.ext he.symm)),zero_mul]
  · simp


theorem Mild.spend_mono (h : Mild g) {L' M' : Run e}
    (hl : ∀ᶠ n in e.u, L' n ≤ L n) (hm : ∀ᶠ n in e.u, M' n ≤ M n) :
    spend g L' M' x ≤ spend g L M x :=
  h.restrict id (fun _ _ _ _ => rfl) hl hm

theorem Mild.spend_wider (h : Mild g) {L' M' : Run e}
    (hl : L'.w < L.w) (hm : M'.w < M.w) :
    spend g L' M' x ≤ spend g L M x :=
  h.spend_mono ((L'.eventual_lt L hl).mono (fun _ => le_of_lt))
    ((M'.eventual_lt M hm).mono (fun _ => le_of_lt))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
