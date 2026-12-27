module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Query

/-!
# Echoes and transposition

The crucial lower bound for query volume. We transpose through the Laurent
graph, using incidence columns on both query and coefficient sides. The
extra price of the echo (to be estimated from above by a maximum principle)
has to cover the deficit in query volume, up to twice the transposition
cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Classical

variable {e : Env} {A P : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}

variable {p : Pane H g} [Fintype ι]

/-- Echo entries. -/
abbrev Letters (ι : Type) (B : Run e) := ∀ n, Fin (B n) → ι → ℕ → ℂ

variable (N : Run e) {B : Run e}

/-- Echo modes. -/
def echo (m : Letters ι B) : Op (N.double.lab ι) B.slot :=
  fun n => Matrix.of fun j k => m n k j.1 j.2

@[simp] theorem echo_entry (m : Letters ι B) (n j k) :
    echo N m n j k = m n k j.1 j.2 := rfl

namespace Trans

abbrev src (ι : Type) [Fintype ι] (N B : Run e) := N.lab ι + B.slot

variable (g) (m : Letters ι B)

def feed (i : ι) : Op (N.slot + N.double.slot) (src ι N B) :=
  rows (take i ◆ fst _ _ _) (take i ◆ cols (grid g N N.double) (echo N m))

def sheet (n) : (src ι N B).atIdx n → ι → Band (N n) (2*N n) → ℂ
  | .inl j => modeColumn g j.1 j.2
  | .inr u => echoColumn (m n) u


theorem feed_entry (n j i k) :
    feed g N m i n k j = sheet g N m n j i k := by
  rcases k with k|k
  · rw [feed,rows_inl,take_entry]
    rcases j with ⟨j,l⟩|u
    · rw [fst_inl_apply]
      exact if_congr Prod.ext_iff rfl rfl
    · rw [fst_inr_apply]; rfl
  · rw [feed,rows_inr,take_entry]
    rcases j with j|u
    · rw [cols_inl_apply]; rfl
    · rw [cols_inr_apply]; rfl

abbrev Bars (ι : Type) (N : Run e) :=
  ∀ n, Mixer ι (N n)

variable (a : Bars ι N)

def slider (i : ι) : Op (N.double.slot + N.slot) (N.slot + N.double.slot) :=
  fun n => Matrix.of (a n i)

def remix (i : ι) :=
  slider N a i ◆ feed g N m i

def sendback : Op (N.double.lab ι) (src ι N B) :=
  stack fun i => fst _ _ _ ◆ remix g N m a i

theorem remix_entry (n j i k) :
    remix g N m a i n k j = runs (a n) (sheet g N m n j) i k := by
  rw [remix,mm_apply,Matrix.mul_apply]
  simp only [feed_entry]
  rfl

theorem sendback_entry (n j i k) :
    sendback g N m a n (i,k) j = runs (a n) (sheet g N m n j) i (.inl k) := by
  rw [sendback,stack_entry,mm_apply,fst_mm_apply,remix_entry]


theorem sum_lab {P : Slot} (n : ℕ) (f : (tag ι * P).atIdx n → ℂ) :
    ∑ j, f j = ∑ i : ι, ∑ k, f (i,k) := Fintype.sum_prod_type _

variable {g N m a}
variable {y : ∀ n, B.slot.atIdx n → X}


private theorem diag_mm_entry {P Q : Slot} (d : ∀ n, P n → ℂ) (f : Op P Q) (n i j) :
    (diagOp d ◆ f) n i j = d n i * f n i j := by simp

theorem identities {n} {d : ∀ n, B.slot.atIdx n → ℂ}
    (h : ∀ j, Reads p (y n) (runs (a n) (sheet g N m n j))
      (fun t => d n t * snd (N.lab ι) B.slot ℂ n t j)) :
    (∀ i, (ear g N.double N i ◆ sendback g N m a) n = remix g N m a i n) ∧
    (query p N.double y ◆ sendback g N m a) n =
      (diagOp d ◆ snd _ _ _) n := by
  constructor
  · intro i
    ext k j : 2
    rw [ear,rows_mm,remix_entry]
    rcases k with k|k
    · rw [rows_inl,take_entry,sendback_entry]
    · rw [rows_inr,mm_assoc,take_entry, mm_apply, Matrix.mul_apply,sum_lab]
      simp -index only [grid_entry,sendback_entry]
      exact ((h j).1 i k).symm
  · ext t j : 2
    rw [diag_mm_entry,mm_apply,Matrix.mul_apply,sum_lab]
    simp -index only [query_entry,sendback_entry]
    exact ((h j).2 t).symm


theorem decode {c : ℕ → ℝ} {s}
    (hc : e.Pays c s)
    (h : ∀ᶠ n in e.u, Transposes p (N n) (y n) (m n) (c n)) :
    ∃ S : Op (N.double.lab ι) (src ι N B),
    (∀ i, ∃ l, e.Cost l s ∧
      ∀ᶠ n in e.u, (l ◆ feed g N m i) n = (ear g N.double N i ◆ S) n) ∧
    ∃ D : Op B.slot B.slot, e.Cost D s ∧
      (∀ᶠ n in e.u, (query p N.double y ◆ S) n = (D ◆ snd _ _ _) n) ∧
      ∃ r, e.Cost r s ∧ ∀ᶠ n in e.u, (D ◆ r) n = (1 : Op B.slot B.slot) n := by
  unfold Transposes at h
  obtain ⟨a,h⟩ := eventually_select h
  obtain ⟨d,hd⟩ := eventually_select (h.mono (fun n hn => Classical.skolem.mp hn.2.2))

  obtain ⟨cost,r,cr,_,dr⟩ := diag_cost_pair (P:=B.slot) (d:=d) hc
    (hd.mono fun _ hn u => ⟨(hn u).1,(hn u).2.1⟩)
  have rd : ∀ᶠ n in e.u, ∀ j, Reads p (y n) (runs (a n) (sheet g N m n j))
      (fun t => d n t * snd (N.lab ι) B.slot ℂ n t j) := by
    filter_upwards [h,hd] with n hn hd j
    rcases j with j|u
    · convert hn.2.1 j.1 j.2 using 1
      · rfl
      funext; rw [snd_inl_apply,mul_zero]; rfl
    · convert (hd u).2.2 using 1
      · rfl
      funext t
      rw [snd_inr_apply]
      split_ifs <;> simp_all only [mul_one,mul_zero]
  let S := sendback g N m a
  have id := rd.mono (fun n hn => identities (d:=d) hn)
  refine ⟨S,fun i => ⟨slider N a i,?_,id.mono fun _ hn => (hn.1 i).symm⟩,
    _,cost,id.mono fun _ hn => hn.2,_,cr,dr⟩
  exact cost_entries hc (h.mono fun n hn => hn.1 i)

end Trans


variable [Nonempty ι]

/-- Echo bill, normalized by query width for easy comparison with
per-dimension volumes. -/
def pitch (g : Note.Graph ι) (N : Run e) (m : Letters ι B)
    (x : ι → Cloud e A) (o : Cloud e A) :=
  bill (batch B.slot o) (air (echo N m)) (coil g N N.double x) / B.w

variable {N} {m : Letters ι B}
variable {x : ι → Cloud e A}

/-- Lower bound wherever the instrument successfully transposes. -/
theorem pitch_lower {c : ℕ → ℝ} {s}
    {y : ∀ n, B.slot.atIdx n → X}
    (hc : e.Pays c s)
    (hm : e.Tame (echo N m))
    (h : ∀ᶠ n in e.u, Transposes p (N n) (y n) (m n) (c n))
    {U : Cell e A B.slot}
    (hq : Send (desk g N.double N x) (query p N.double y) U) (o : Cloud e A) :
    vol o - vol U - 2*s ≤ pitch g N m x o := by
  obtain ⟨S,hS,D,hD,re,d,hd,id⟩ := Trans.decode hc h
  have hg := mild p
  have rel : bill (batch B.slot o) (air D) (shift s U) ≤
      bill (batch B.slot o) (air (echo N m)) (coil g N N.double x) := by
    apply relay hg.ok hm hD.tame
    intro T h₁ _ h₂
    suffices hs : Send T S (shift s (desk g N.double N x)) from
      (hs.mm (hq.shifted s)).congr re
    rw [← hg.desk_shift,hg.sends]
    intro i
    obtain ⟨l,hl,he⟩ := hS i

    have ht : Send T (Trans.feed g N m i) (batch _ (x i)) :=
      (duo_batch _).feed.mpr ⟨h₁.mm (packed.gives i),h₂.mm (packed.gives i)⟩
    exact (ht.mix hl).congr he
  have hd' : Send (batch B.slot (shift (-s) o)) d (batch B.slot o) := by
    simpa using Send.batchCost hd (shift (-s) o)
  have test := (bill_before hD.tame hd').trans rel
  rw [bill_alike .one id, air_one,bill_one] at test
  rw [pitch,le_div_iff₀ B.wp]
  refine le_trans ?_ ((sub_le_sub (cash_mono le_sup_left) le_rfl).trans test)
  simp only [cash,vol_batch,vol_shift,mass_eq]
  apply le_of_eq; ring


theorem pitch_upper {o o' : Cloud e A} (ho : o' ≤ o)
    (h : Send (batch B.slot o') (echo N m) (coil g N N.double x)) :
    pitch g N m x o ≤ vol o - vol o' := by
  rw [pitch,div_le_iff₀ B.wp]
  refine (bill_shrink (batch_mono ho) h.carry).trans ?_
  rw [cash_batch,cash_batch]; exact le_of_eq (by ring)

private theorem echo_approx (hg : Mild g)
    {r s t : ℝ} (hx : ∀ i, Box r (x i))
    (hs : 0 ≤ s) (deep : t + r ≤ -r)
    (i : ι)
    {a : Op N.slot B.slot} (ha : e.Cost a s)
    {b : Op N.double.slot B.slot} (hb : e.Cost b s)
    (err : e.Cost (echo N m - (grid g N N.double ◆ plant i ◆ a + plant i ◆ b)) t) :
    pitch g N m x (shift r 0) ≤ r - vol (x i) + s := by
  have ho : shift (-s) (x i) ≤ shift r 0 := by
    simpa using shift_mono (neg_nonpos.mpr hs) (hx i).2
  suffices h : Send (batch B.slot (shift (-s) (x i))) (echo N m) (coil g N N.double x) by
    simpa [sub_eq_add_neg,add_assoc,add_comm s] using pitch_upper ho h
  have low := hg.coil_lower (L:=N) (M:=N.double) (fun j => (hx j).1)
  have k := Send.tiny (X:=batch B.slot (shift (-s) (x i))) err deep
    (by simpa [batch_shift] using batch_mono (P:=B.slot) ho) low

  have sa := Send.batchCost ha (shift (-s) (x i))
  have sb := Send.batchCost hb (shift (-s) (x i))
  simp only [shift_shift,add_neg_cancel,shift_zero] at sa sb
  rw [← sub_add_cancel (echo N m) _]
  exact k.add (((sa.mm (packed.has i)).mm hg.add_coil).add
    ((sb.mm (packed.has i)).weaken hg.le_coil))

variable {α ε : ℝ} (I : Instrument p α ε)

/-- Internal echo columns. -/
def letters (B : Run e) (z : ℕ → X) : Letters ι B :=
  fun n => I.echo (B n) (z n)

theorem tame_echo {z : ℕ → X} (hz : ∀ n, z n ∈ H.outside) :
    e.Tame (echo N (letters I B z)) := by
  obtain ⟨c,hc⟩ := I.crude
  refine (cost_entries ((N.double.pays_growth |c|).pref (abs_nonneg c)) ?_).tame
  refine Eventually.of_forall fun n j u => (hc (B n) _ (hz n) u j.1 j.2).trans ?_
  refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
  exact mul_le_mul (le_abs_self _) (by exact_mod_cast j.2.isLt.le) (by positivity) (abs_nonneg _)


omit [Nonempty ι] in
theorem plant_mm_entry {P Q : Slot} (i : ι) (b : Op P Q) (n) (j : ι) (k l) :
    (plant i ◆ b) n (j,k) l = if j = i then b n k l else 0 := by
  rw [← play_key (f:=plant i ◆ b),play_mm,play_plant,play_key]

theorem pitch_edge {r : ℝ} (deep : 2*r ≤ α*N.w)
    (hε : 0 ≤ ε)
    (hx : ∀ i, Box r (x i))
    (i : ι) {z : ℕ → X} (hz : ∀ᶠ n in e.u, z n ∈ (H.hole i).edge) :
    pitch g N (letters I B z) x (shift r 0) ≤
      r - vol (x i) + ε * (2*N.w) := by
  obtain ⟨C,hC⟩ := I.edge
  obtain ⟨a,ha⟩ := eventually_select
    (hz.mono (fun n hn => Classical.skolem.mp (fun u => hC (B n) u i _ hn (N n))))
  obtain ⟨b,hb⟩ := eventually_select (ha.mono (fun _ => Classical.skolem.mp))
  let A : Op N.slot B.slot := fun n => Matrix.of fun j u => a n u j
  let B' : Op N.double.slot B.slot := fun n => Matrix.of fun j u => b n u j
  have hc := (N.double.pays_growth ε).pref (abs_nonneg C)
  rw [Run.double_w] at hc
  simp only [Run.double_len,Nat.cast_mul,Nat.cast_ofNat] at hc

  have hA : e.Cost A (ε * (2*N.w)) := by
    apply cost_entries hc
    filter_upwards [hb] with n hn j u
    exact ((hn u).1 j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hB : e.Cost B' (ε * (2*N.w)) := by
    apply cost_entries hc
    filter_upwards [hb] with n hn j u
    exact ((hn u).2.1 j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have := N.wp
  refine echo_approx (mild p) hx (by positivity) (t := -α * N.w) (by linarith) i hA hB ?_
  apply cost_entries ((N.pays_growth (-α)).pref (abs_nonneg C))
  filter_upwards [hb] with n hn j u
  rcases j with ⟨j,k⟩
  rw [Mat.sub_apply,Matrix.sub_apply,Mat.add_apply,Matrix.add_apply,
    plant_mm_entry, ← mm_assoc, mm_apply,Matrix.mul_apply]
  simp -index only [plant_entry,grid_entry]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  exact (hn u).2.2 j k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
