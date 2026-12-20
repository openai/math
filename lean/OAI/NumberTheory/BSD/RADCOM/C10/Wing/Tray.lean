module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Fold
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Individual
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Solo
open Sheet Term
open scoped Classical

variable {I I' K : Type} [Fintype I] [Fintype I'] [Fintype K]
  (B : Solo I K) (s : Kit)

def hall : s.N.Ob := s.tray B.atom

def tile (l : K → ℝ) (i : K) : s.N.Ob :=
  s.window (B.ind i) (B.ink i) 0 (l i)

def area (l : K → ℝ) : s.N.Ob := Finset.univ.ten (B.tile s l)

def send (l : K → ℝ) : s.N.Arr := s.trayProject B.atom 0 l

abbrev room (P : Pins I) : Term s P (B.hall s) := B.section s P

def view (P : Pins I) (l : K → ℝ) : Term s P (B.area s l) :=
  (B.room s P).map _ (B.send s l)

def tileView (P : Pins I) (l : K → ℝ) (i : K) : Term s P (B.tile s l i) :=
  (s.query P (B.ind i) (B.ink i)).map _
    (s.project (B.ind i) (B.ink i) 0 (l i))


private def people : Individuals I K := ⟨B.ind, B.ink, 0⟩

private lemma room_eq (P : Pins I) :
    B.room s P = (people B).term s P := by
  rw [← ((people B).term s P).map_id, Individuals.term, Term.map_cast]
  rfl

/-- Place queries into new anchor set. -/
def place (f : I ↪ I') : Solo I' K := ⟨fun i => (B.ind i).map f, B.ink⟩

theorem hall_place (f : I ↪ I') :
    (B.place f).hall s = B.hall s :=
  Finset.ten_congr rfl fun _ _ => s.full_map _ _ _

theorem area_place (f : I ↪ I') (l) :
    (B.place f).area s l = B.area s l :=
  Finset.ten_congr rfl fun _ _ => s.window_map _ _ _ _ _

theorem send_place (f : I ↪ I') (l) :
    (B.place f).send s l = B.send s l :=
  Finset.ten_congr rfl fun _ _ => s.project_map _ _ _ _ _

variable [s.Law] {P : Pins I} {P' : Pins I'}

theorem room_place (e : PinEmb P P') :
    (B.place e.anc).room s P' =
      ((B.room s P).lift e).cast (B.hall_place s e.anc).symm := by
  ext c : 1
  rw [room_eq, eval_cast, eval_lift, room_eq, Individuals.eval_term, Individuals.eval_term]
  congr 1
  unfold Individuals.adjoin
  congr 1
  funext i
  exact (Ind.map_trans ..).symm

theorem view_place (e : PinEmb P P') (l) :
    (B.place e.anc).view s P' l =
      ((B.view s P l).lift e).cast (B.area_place s e.anc l).symm := by
  rw [view, view, B.room_place s e, send_place, lift_map, map_cast, cast_map]

theorem on_send (l) : B.send s l :ₒ B.hall s ⟶ B.area s l :=
  s.trayProject_on ..

omit [Fintype K] in
theorem apart_tile (l) : Pairwise (fun i j => (B.tile s l i).Apart (B.tile s l j)) := by
  intro i j h
  unfold tile
  kit_apart
  exact B.ink.injective.ne h

open Arr in
omit [s.Law] in
private lemma project_pair {X Y Z W : s.N.Ob} {f g : s.N.Arr}
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Z ⟶ W) (U : Term s P X) :
    (U.amp Z).map (Y * W) (f * g) ≤ (U.map Y f).amp W := by
  have e : f * g = (Y.id * g) ⊚ (f * Z.id) := by
    rwₒ [← comp_mul_comp, id_comp, comp_id]
  rwₒ [e, ← Term.map_map (Y := Y * Z), ← U.amp_map hf]
  exact map_id_mul_amp_le _ hg

private def pick (i : K) : Unit ↪ K := ⟨fun _ => i, fun _ _ _ => rfl⟩

private lemma off_pick (i : K) :
    offRange (pick i) = Finset.univ.erase i := by ext; simp [offRange, pick, eq_comm]

private def rest (i : K) : s.N.Ob :=
    (Finset.univ.erase i).ten fun j => s.full (B.ind j) (B.ink j)

private lemma hall_eq (i : K) :
    s.full (B.ind i) (B.ink i) * B.rest s i = B.hall s :=
  mask_eq (B.apart_tile s (fun j => (B.ind j).h)) _ (Finset.mem_univ i)

private lemma room_le (P : Pins I) (i : K) :
    B.room s P ≤
      ((s.query P (B.ind i) (B.ink i)).amp (B.rest s i)).cast (B.hall_eq s i) := by
  have sub : (Individuals.single (B.ind i) (B.ink i)).Sub
      (people B) (.refl _) (pick i) :=
    ⟨fun _ => (Ind.map_refl _).symm, fun _ => rfl, fun _ _ => rfl⟩
  intro c
  have h := sub.eval_le s (.refl _) rfl c
  rw [off_pick] at h
  rw [room_eq, eval_cast, eval_amp, ← Individuals.term_single, eval_cast]
  exact h

/-- Joint exit constrained by each individual. -/
theorem view_le (P : Pins I) (l) (i : K) :
    B.view s P l ≤ mask (B.apart_tile s l) (B.tileView s P l) Finset.univ i := by
  let f j := s.project (B.ind j) (B.ink j) 0 (l j)
  let g := (Finset.univ.erase i).ten f
  have e : B.send s l = f i * g := by
    change Finset.univ.ten f = _
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    exact Finset.ten_insert (Finset.notMem_erase _ _)
      (fun _ _ _ _ h => s.commuteTrayProject B.atom 0 l h)
  have hg : g :ₒ B.rest s i ⟶ (Finset.univ.erase i).ten (B.tile s l) := by
    apply Arr.ten_on
    exact fun _ _ => s.project_on ..
  rw [mask_def _ _ (Finset.mem_univ i)]
  apply (map_mono (B.room_le s P i) _ _).trans
  rw [map_cast, e]
  have e₀ : B.tile s l i * _ = B.area s l :=
    mask_eq (B.apart_tile s l) _ (Finset.mem_univ i)
  rw [← cast_map _ e₀]
  exact cast_mono (project_pair s (s.project_on ..) hg _) _

theorem rk_area {l : K → ℝ} (hl : 0 ≤ l) (hw : ∀ i, l i ≤ (B.ind i).b) :
    (B.area s l).rk = ∏ i, l i := by
  change (s.trayWindows B.atom 0 l).rk = _
  rw [s.rk_trayWindows B.atom 0 l hl (fun i => by rw [Pi.zero_apply, sub_zero]; exact hw i)]
  simp
  rfl

omit [Fintype K] in
theorem rk_tile {l : K → ℝ} (hl : 0 ≤ l) (hw : ∀ i, l i ≤ (B.ind i).b) (i : K) :
    (B.tile s l i).rk = l i := by
  rw [tile, s.rk_window (B.ind i) _ (l := 0) (hl i) (by simpa using hw i)]
  simp

variable {X : HMat I}

/-- Kernel on sending. -/
def spill (P : Pins I) (l : K → ℝ) : Term s P (B.hall s) :=
  (B.room s P).lost (B.area s l) (B.send s l)

theorem eval_spill (c : Ctx P) (l) :
    (B.spill s P l).eval c =
      (B.room s P).eval c ⊓ ((c.board s).id * B.send s l).ker := by
  rw [spill, lost, eval_inf, eval_comap _ _ (B.on_send s l),
    ← inf_assoc, inf_eq_left.mpr (eval_le ..)]
  rfl

theorem room_balance (hx : P.Legal X) (l) :
    (B.view s P l).rk X + (B.spill s P l).rk X = (B.room s P).rk X :=
  balance hx ..

private theorem head_unit (hx : P.Legal X)
    (h : B.res s.a X = (s.a : ℝ)⁻¹ • 1) (hw : ∀ i, 1 ≤ (B.ind i).b) :
    (B.view s P 1).rk X = 1 ∧ (B.room s P).rk X = 1 := by
  obtain ⟨c,w⟩ := hx.exists_ctx s
  obtain ⟨ker,img⟩ := s.unit_tray B w h hw
  have rb : (B.spill s P 1).rk X = 0 := by
    rw [← rk_bot (s := s) (Y := B.hall s) hx]
    apply mul_left_cancel₀ (w.pos_core s).ne'
    rw [← w.len_eval hx, ← w.len_eval hx, eval_spill]
    exact congrArg _ ker
  have ra : (B.area s 1).rk = 1 := by
    rw [B.rk_area s zero_le_one hw]
    simp
  have rv : (B.view s P 1).rk X = 1 := by
    calc
      _ = (⊤ : Term s P (B.area s 1)).rk X := by
        apply mul_left_cancel₀ (w.pos_core s).ne'
        rw [← w.len_eval hx, ← w.len_eval hx, view, eval_map _ _ (B.on_send s 1)]
        exact congrArg _ img
      _ = 1 := (rk_top hx).trans ra
  exact ⟨rv, by rw [← B.room_balance s hx 1, rb, rv, add_zero]⟩

/-- Long exits on unit-residual section read back its full rank. -/
theorem view_unit (hx : P.Legal X)
    (h : B.res s.a X = (s.a : ℝ)⁻¹ • 1)
    {l : K → ℝ} (hl : 1 ≤ l) (hw : ∀ i, l i ≤ (B.ind i).b) :
    (B.room s P).rk X = 1 ∧
    (B.view s P l).rk X = 1 ∧
    (B.view s P l).Readable X := by
  have wide (i) : 1 ≤ (B.ind i).b := (hl i).trans (hw i)
  obtain ⟨r1, r⟩ := B.head_unit s hx h wide
  let f := s.trayBetween B.atom 0 l 0 1
  have hf : f :ₒ B.area s l ⟶ B.area s 1 := s.trayBetween_on ..

  have small (i) : Set.Ico (0 : ℝ) 1 ⊆ Set.Ico 0 (l i) :=
    Set.Ico_subset_Ico le_rfl (hl i)
  have c : f ⊚ B.send s l = B.send s 1 :=
    s.trayProject_comp B.atom (fun i =>
      Set.Ico_subset_Ico le_rfl ((hw i).trans (B.ind i).fits)) small
  have rf : ((B.view s P l).map (B.area s 1) f).rk X = 1 := by
    rw [view, map_map _ (B.on_send s l) hf, c]
    exact r1
  have rv : (B.view s P l).rk X = 1 :=
    le_antisymm ((rk_map_le hx ..).trans_eq r) (rf ▸ rk_map_le hx ..)
  refine ⟨r, rv, _, f, ?_, hf, s.trayBetween_epi B.atom small, rf.trans rv.symm⟩
  rw [B.rk_area s zero_le_one wide]
  simp

private def lone (v : Ind I) (k : ℕ) : Solo I Unit := ⟨fun _ => v, (Individuals.single v k).ink⟩

omit [s.Law] in
private theorem lone_res (v : Ind I) (k : ℕ) (h : v.b = s.M X v.col + 1) :
    (lone v k).res s.a X = (s.a : ℝ)⁻¹ • 1 := by
  change HMat.diag (fun _ => v.b / s.a) - X.pull v.col = _
  rw [HMat.diag_const, HMat.pull_col, HMat.scalar_eq_smul, ← sub_smul, h, Kit.M]
  congr 1
  have : (0 : ℝ) < s.a := by exact_mod_cast s.pos
  field_simp
  ring

theorem query_unit (hx : P.Legal X) (v : Ind I) (k : ℕ) (h : v.b = s.M X v.col + 1)
    {r : ℝ} (hr : 1 ≤ r) (hw : r ≤ v.b) :
    let U := s.query P v k
    U.Sends X (s.window v k 0 r) (s.project v k 0 r) ∧
    (U.map (s.window v k 0 r) (s.project v k 0 r)).Readable X := by
  let B := lone v k
  let l : Unit → ℝ := fun _ => r
  have eh : B.hall s = s.full v k := Individuals.tray_single s v k
  have ea : B.area s l = s.window v k 0 r := Finset.ten_univ_unique _ ()
  have ef : B.send s l = s.project v k 0 r := Finset.ten_univ_unique _ ()
  have q : s.query P v k = (B.room s P).cast eh := by
    rw [room_eq]; exact (Individuals.term_single ..).symm
  obtain ⟨h₁,h₂,h₃⟩ := B.view_unit s hx (lone_res s v k h)
    (l := l) (fun _ => hr) (fun _ => hw)
  dsimp only
  rw [q, ← ea, ← ef]
  constructor
  · rw [Sends, map_cast, rk_cast, h₁]
    exact h₂
  · rw [map_cast]
    exact h₃

end OAI.NumberTheory.BSD.RADCOM.C10.Solo
