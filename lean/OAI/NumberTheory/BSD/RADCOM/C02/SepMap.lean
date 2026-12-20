module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCatService
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.TowerBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Transport of separation across category maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {C B : Sheet} {k D : ℕ}

@[wt]
theorem rowMix_on (A : C.Ob) (g : Mixer k D) :
    rowMix A g :ₒ (rows A k D).total ⟶ (rows A k D).total :=
  Stack.mat_on ..

variable {F : C.Map B}

/-- The link comparing the two direct sums. -/
abbrev rowLink (l : F.Link) (D : ℕ) : F.Link :=
  Map.Link.sum (fun _ : Fin D => l)

theorem rowLinked (l : F.Link) (D : ℕ) :
    Map.LinkedStack (row l.src D) (row l.tgt D) (fun _ => l) (rowLink l D) :=
  Map.Link.linkedStack_sum _

abbrev rowsLink (l : F.Link) (k D : ℕ) : F.Link :=
  rowLink (rowLink l D) k

theorem rowsLinked (l : F.Link) (k D : ℕ) :
    Map.LinkedStack (rows l.src k D) (rows l.tgt k D)
      (fun _ => rowLink l D) (rowsLink l k D) :=
  rowLinked (rowLink l D) k

theorem cut_rowRepeat [F.PP] (l : F.Link) (U : C.Cut) :
    (rowsLink l k D).cut (rowRepeat l.src k D U) =
      rowRepeat l.tgt k D ((rowLink l D).cut U) :=
  (rowsLinked l k D).cut_box _

theorem arr_rowMix [C.Linear ℚ] [B.Linear ℚ] (l : F.Link) (g : Mixer k D) :
    (rowsLink l k D).arr (rowsLink l k D) (rowMix l.src g) = rowMix l.tgt g := by
  unfold rowMix
  rw [(rowsLinked l k D).arr_mat (rowsLinked l k D) (fun _ _ => Stack.mat_on ..)]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  rw [(rowLinked l D).arr_mat (rowLinked l D)]
  · simp [Arr.qsmul_rat, Map.Link.arr_sca]
  · simp [Arr.qsmul_rat, row]

section
variable [C.Length] [B.Length] [F.PP] [F.LengthPreserving] {r : Request}

theorem distSq_cut {n : ℕ} (δ : ℝ) (l : F.Link) (u v : Fin n → C.Cut)
    (hu : ∀ i, u i ≤ l.src.full) (hv : ∀ i, v i ≤ l.src.full) :
    distSq δ (fun i => l.cut (u i)) (fun i => l.cut (v i)) = distSq δ u v := by
  simp [distSq, ← Map.Link.cut_inf,
    l.len_cut (inf_le_of_left_le (hu _)), l.len_cut (inf_le_of_left_le (hv _))]

theorem catDispl_cut [C.Linear ℚ] [B.Linear ℚ] (l : F.Link) (x : r.ix → C.Cut)
    (g : Mixer k r.D) :
    catDispl r l.tgt (fun i => (rowLink l r.D).cut (x i)) k g =
    catDispl r l.src x k g := by
  simp only [catDispl, ← cut_rowRepeat, ← arr_rowMix]
  have a : rowMix l.src g :ₒ (rowsLink l k r.D).src ⟶ (rowsLink l k r.D).src := rowMix_on ..
  simp only [← Map.Link.cut_map _ _ _ a]
  rw [distSq_cut]
  · exact fun _ => Stack.box_le_full ..
  · intro i; rw [← a.tgt]; exact Arr.map_le_full ..

theorem CatMeets.link (c : Nonempty (C.Linear ℚ)) (b : Nonempty (B.Linear ℚ))
    (l : F.Link) {x : r.ix → C.Cut}
    (hx : CatMeets r l.src x) :
    CatMeets r l.tgt (fun i => (rowLink l r.D).cut (x i)) := by
  obtain ⟨_⟩ := c
  obtain ⟨_⟩ := b
  exact {
    one := l.rk_tgt.trans hx.one
    onRow := fun i => (rowLink l r.D).cut_le_full _
    anti := (rowLink l r.D).cut_mono.comp_antitone hx.anti
    upper := fun i => by rw [catDispl_cut]; exact hx.upper i
    lower := by rw [catDispl_cut]; exact hx.lower }

theorem CatMeets.of_link (c : Nonempty (C.Linear ℚ)) (b : Nonempty (B.Linear ℚ))
    (l : F.Link) {x : r.ix → C.Cut}
    (onRow : ∀ i, x i ≤ (row l.src r.D).total.full) (anti : Antitone x)
    (hx : CatMeets r l.tgt (fun i => (rowLink l r.D).cut (x i))) :
    CatMeets r l.src x := by
  obtain ⟨_⟩ := c
  obtain ⟨_⟩ := b
  exact {
    one := l.rk_tgt.symm.trans hx.one
    onRow := onRow
    anti := anti
    upper := fun i => by rw [← catDispl_cut]; exact hx.upper i
    lower := by rw [← catDispl_cut]; exact hx.lower }

theorem CatMeets.lift (c : Nonempty (C.Linear ℚ)) (b : Nonempty (B.Linear ℚ))
    (l : F.Link) {y : r.ix → B.Cut}
    (hy : CatMeets r l.tgt y)
    (hl : ∀ i, ∃ U, (rowLink l r.D).cut U = y i) :
    Has r C := by
  choose x hx using hl
  let s (i : r.ix) := Finset.univ.filter (i ≤ ·)
  have mem {i j} : j ∈ s i ↔ i ≤ j := by simp [s]
  refine ⟨l.src, fun i => (s i).sup x ⊓ (rowLink l r.D).src.full,
    CatMeets.of_link c b l (fun _ => inf_le_right) ?_ ?_⟩
  · exact fun _ _ e => inf_le_inf (Finset.sup_mono
      (fun _ h => mem.mpr (e.trans (mem.mp h)))) le_rfl
  · simp only [Map.Link.cut_inf, Map.Link.cut_finset_sup, Map.Link.cut_full, hx]
    refine (congrArg (CatMeets r l.tgt) (funext fun i => ?_)).mpr hy
    exact le_antisymm
      (inf_le_left.trans (Finset.sup_le fun _ e => hy.anti (mem.mp e)))
      (le_inf (Finset.le_sup (mem.mpr le_rfl)) (hy.onRow i))

end

theorem transfer_proof : Transfer where
  map F _ _ _ _ c b h := by
    obtain ⟨A, x, hx⟩ := h
    rw [← F.src_link (F.dom_all A)] at hx
    exact ⟨_, _, hx.link c b _⟩

end OAI.NumberTheory.BSD.RADCOM.Sep
