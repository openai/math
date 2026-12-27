module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge

/-!
# Literal levels calculate expression lengths
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Canvas

variable {C : Canvas} {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Pencil}
  [∀ i, (P i).IsArith] {a : ι → ℚ} {p : Pole} {I : Index} {x : Lists I (Box P a)}

omit [Fintype ι] [DecidableEq ι] [∀ i, (P i).IsArith] in
private theorem leaf_jet_iff {i : ι} {b : (P i).Point}
    (hx : BB (C.scale ι) C.F p x) (t : ℝ) :
    C.leaf P a p I (.jet i b) t x ↔
      ∀ᶠ r in pairs (C.scale ι) I,
        Vanish P (degrees P a r.n) i b (rows t r.n) (delta x r) := by
  constructor
  · rintro ⟨y,he,-,hy⟩
    have hh := pairs_tendsto (C.scale ι) I
    filter_upwards [(cost_sub_zero_iff_pairs ..).mp he, hh.eventually hy] with r he hy
    rw [he]; exact (hy _).sub (hy _)
  · intro h
    obtain ⟨g,hg,hg'⟩ := pairs_center h
    exact ⟨center g x, cost_sub_center hg x, hx.sub (hx.reindex g), hg'⟩

omit [∀ i, (P i).IsArith] in
private theorem in_const (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x) (t c : ℝ) :
    In (C.read P a p I x) ((Score.const c).level t) ↔ t ≤ c ∨ cost (C.scale ι) x = 0 := by
  rw [Score.level_const]
  split
  · simp [*]
  · rw [in_bot, roomRead_eq_zero hp hx]; simp [*]

theorem in_mark (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x)
    {m : Marker P} (hm : m.AtLevel C.F) (t : ℝ) :
    In (C.read P a p I x) ((C.mark P a p m).level t) ↔ C.leaf P a p I m t x := by
  cases m with
  | jet =>
    rw [mark, leaf_jet_iff hx]
    exact in_jetScore hp hm hx t
  | pin d =>
    rw [mark, leaf]
    split
    · rename_i hd
      have hd' : d.Valid C.F := ⟨hd.1,hm hd⟩
      rw [pinScore_level hp hd' hd.2]
      exact in_roomCut hp (hp.sub (hd'.smul _)) (depress_le p hd.2.le t) hx
    · rename_i hd
      rw [pinScore_eq_zero hd]
      exact in_const hp hx _ 0

theorem in_eval (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x)
    {e : Term (Marker P)} (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    In (C.read P a p I x) ((e.eval (C.mark P a p)).level t) ↔ C.level P a p I e t x := by
  classical
  induction e generalizing x t with
  | atom =>
    rw [Term.eval, level]
    exact in_mark hp hx (he _ (by simp)) _
  | const =>
    rw [Term.eval, level]
    exact in_const hp hx _ _
  | shift e c ih =>
    rw [Term.vars_shift] at he
    rw [Term.eval, level, Score.level_shift]
    exact ih hx he _
  | scale e c ih =>
    rw [Term.vars_scale] at he
    rw [Term.eval, level]
    split
    · rename_i hc
      rw [Score.level_scale _ hc]
      exact ih hx he _
    · rename_i hc
      rw [Score.scale_of_nonpos _ (le_of_not_gt hc)]
      exact in_const hp hx _ 0
  | inf e f ih ih' =>
    rw [Term.vars_inf] at he
    rw [Term.eval, level, Score.level_inf, in_inf]
    exact and_congr (ih hx (fun _ h => he _ (Finset.mem_union_left _ h)) _)
      (ih' hx (fun _ h => he _ (Finset.mem_union_right _ h)) _)
  | add e f ih ih' =>
    rw [Term.vars_add] at he
    rw [Term.eval, level, Score.level_add]
    simp only [in_iInf]
    refine forall_congr' fun r => forall_congr' fun s => imp_congr_right fun _ => ?_
    have h₁ : ∀ m ∈ e.vars, m.AtLevel C.F := fun _ h => he _ (Finset.mem_union_left _ h)
    have h₂ : ∀ m ∈ f.vars, m.AtLevel C.F := fun _ h => he _ (Finset.mem_union_right _ h)
    rw [in_sup]
    constructor
    · rintro ⟨y,z,hy',hz',e⟩
      obtain ⟨y,hy,rfl⟩ := roomRead_surj hp y
      obtain ⟨z,hz,rfl⟩ := roomRead_surj hp z
      exact ⟨y,z,(roomRead_eq hp (hy.add hz) hx).mp ((roomRead_add hp hy hz).trans e),
        hy,hz,(ih hy h₁ r).mp hy',(ih' hz h₂ s).mp hz'⟩
    · rintro ⟨y,z,he,hy,hz,hy',hz'⟩
      exact ⟨_,_,(ih hy h₁ r).mpr hy',(ih' hz h₂ s).mpr hz',
        (roomRead_add hp hy hz).symm.trans ((roomRead_eq hp (hy.add hz) hx).mpr he)⟩

section

omit [∀ i, (P i).IsArith]

theorem charge_read (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x) :
    Reduced.charge (C.read P a p I x) = cost (C.scale ι) x :=
  charge_roomRead hp hx

theorem read_surj (hp : p.Valid C.F) (z : (C.obj P a p).Test I) :
    ∃ x : Lists I (Box P a), BB (C.scale ι) C.F p x ∧ C.read P a p I x = z :=
  roomRead_surj hp z

theorem read_eq (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x)
    {y : Lists I (Box P a)} (hy : BB (C.scale ι) C.F p y) :
    C.read P a p I x = C.read P a p I y ↔ cost (C.scale ι) (x-y) = 0 :=
  roomRead_eq hp hx hy

theorem read_add (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x)
    {y : Lists I (Box P a)} (hy : BB (C.scale ι) C.F p y) :
    C.read P a p I (x+y) = C.read P a p I x + C.read P a p I y :=
  roomRead_add hp hx hy

end

theorem levelLength_eq (hp : p.Valid C.F)
    {e : Term (Marker P)} (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    C.levelLength P a p e t = size ((e.eval (C.mark P a p)).level t) := by
  unfold levelLength
  refine (congrArg ENNReal.toReal (le_antisymm ?_ ?_)).trans
    (ENNReal.toReal_ofReal (size_nonneg _))
  · refine iSup_le fun I => iSup_le fun x => iSup_le fun hx => iSup_le fun hx' => ?_
    exact (charge_read hp hx).ge.trans ((in_eval hp hx he _).mpr hx').charge_le
  · obtain ⟨I,x,hx',hc⟩ := exists_charge ((e.eval (C.mark P a p)).level t)
    obtain ⟨x,hx,rfl⟩ := read_surj hp x
    exact le_iSup_of_le I (le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le ((in_eval hp hx he _).mp hx')
        (hc.ge.trans (charge_read hp hx).le))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
