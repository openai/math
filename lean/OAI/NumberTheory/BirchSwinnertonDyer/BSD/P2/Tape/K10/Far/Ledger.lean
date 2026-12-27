module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Book


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open Book MeasureTheory

variable {A : Arith} [Shifts A] [H.Good A] {X : A.C} [Neutral X]
variable {b d : ℝ}


namespace Germ

variable (G : Germ)

omit [H.Good A] in
lemma π_sup (h : d ≤ b) (S T : G.Stage b X) :
    G.π h (S ⊔ T) = G.π h S ⊔ G.π h T := by
  obtain ⟨s,rfl⟩ := G.onto S
  obtain ⟨t,rfl⟩ := G.onto T
  rw [← lift_sup, π_lift, π_lift, π_lift, ← lift_sup]
  exact congrArg G.lift (funext fun _ => CategoryTheory.Subobject.push_sup ..)

omit [H.Good A] in
lemma telescope (h : d ≤ b) {Z Z' W : G.Stage b X} {S : G.Stage d X}
    (h0 : Z' ≤ Z) (h1 : G.π h (Z ⊓ W) ≤ S) (h2 : G.π h Z' ≤ S) :
    dirDist (G.π h Z) S ≤ dirDist Z W - dirDist Z' W := by
  let L := (Z ⊓ W) ⊔ Z'
  have sub : L ≤ Z := sup_le inf_le_left h0
  have e : G.π h L ≤ S := by unfold L; rw [π_sup]; exact sup_le h1 h2
  refine (dirDist_mono le_rfl e).trans ((G.dir_π h ..).trans_eq ?_)
  unfold dirDist
  rw [inf_eq_right.mpr sub]
  have id := size_inf_add_size_sup (Z ⊓ W) Z'
  rw [inf_comm Z W, inf_assoc, inf_eq_right.mpr h0, inf_comm W Z', inf_comm W Z] at id
  linarith only [id]

lemma leap (h : d ≤ b) {z s : ℝ → Cut X} {W : G.Stage b X}
    (hz : ∀ n, Visible (z n)) (hs : ∀ n, Visible (s n))
    (go : G.π h (G.bar b z ⊓ W) ≤ G.bar d s) :
    d * (meanRank G.ω z - meanRank G.ω (z ⊓ s)) ≤ G.excess d z s +
      dirDist (G.bar b z) W - dirDist (G.bar b (z ⊓ s)) W := by
  have hi : ∀ n, Visible ((z ⊓ s) n) := fun _ => (hz _).inf (hs _)
  have bounds := G.telescope h
    (G.bar_mono b hi hz (fun _ => inf_le_left)) go
    (by rw [G.π_bar h hi]; exact G.bar_mono d hi hs (fun _ => inf_le_right))
  rw [G.π_bar h hz] at bounds
  rw [excess, ← tendsto_nhds_unique (lim_dir ..)
    ((lim_rank G.ω z).sub (lim_rank G.ω (z ⊓ s)))]
  linarith only [bounds]

lemma tally_mono (h : d ≤ b) (hd : 0 ≤ d) {l : Book X} (hl : Valid l)
    {y : ℝ → Cut X} (hy : ∀ n, Visible (y n)) :
    tally (G.excess d) l y ≤ tally (G.excess b) l y := by
  induction l generalizing y with
  | nil => simp [tally]
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := valid_cons.mp hl
    rw [tally,tally]
    exact add_le_add (G.excess_mono hd h hy hs.toCheap.visible)
      (ih hl (y := y ⊓ s) (fun _ => (hy _).inf (hs.toCheap.visible _)))

lemma tally_nonneg (hb : 0 ≤ b) {l : Book X} (hl : Valid l)
    {y : ℝ → Cut X} (hy : ∀ n, Visible (y n)) :
    0 ≤ tally (G.excess b) l y := by
  induction l generalizing y with
  | nil => simp [tally]
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := valid_cons.mp hl
    rw [tally]
    exact add_nonneg (G.excess_nonneg hb hy hs.toCheap.visible)
      (ih hl (y := y ⊓ s) (fun _ => (hy _).inf (hs.toCheap.visible _)))

end Germ

namespace Ledger

variable {t δ x : ℝ} {P : ℝ → ℝ → Cut X}

structure Stair (P : ℝ → ℝ → Cut X) : Prop where
  cheap x : 0 ≤ x → Cheap (P x)
  anti x x' : 0 ≤ x → x ≤ x' → P x' ≤ P x
  zero : P 0 = ⊤

def Bridges (P : ℝ → ℝ → Cut X) (t δ : ℝ) (G : Germ) (h : d ≤ b) (W : G.Stage b X) : Prop :=
  ∀ x x', 0 ≤ x → x ≤ x' → x' ≤ x + δ → x' ≤ t →
    G.π h (G.bar b (P x) ⊓ W) ≤ G.bar d (P x')

structure Page (P : ℝ → ℝ → Cut X) (t δ x : ℝ) (l : Book X) : Prop where
  valid : Valid l
  finish_ok : Tendsto (fun n => dist (finish l n) (P x n)) atTop (𝓝 0)
  earned (y) : (∀ n, Visible (y n)) →
    ∀ (G : Germ) {d b : ℝ} (_hd : 0 ≤ d) (h : d ≤ b) (W : G.Stage b X),
    Bridges P t δ G h W →
    d * rankLoss G.ω l y ≤ tally (G.excess d) l y +
      dirDist (G.bar b y) W - dirDist (G.bar b (y ⊓ finish l)) W

lemma add_page (hp : Stair P) {l : Book X} (hl : Page P t δ x l)
    {x' : ℝ} (hx : 0 ≤ x) (hle : x ≤ x') (hop : x' ≤ x + δ) (hx' : x' ≤ t) :
    ∃ l', Page P t δ x' l' := by
  have c := hp.cheap x' (hx.trans hle)
  obtain ⟨s,hs,e⟩ := c.approx
  have f : finish (l ++ [s]) = finish l ⊓ s := by simp [finish_append, finish]
  refine ⟨l ++ [s],?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hl.valid _ h
    · rwa [List.mem_singleton.mp h]
  · rw [f]
    have a := hl.finish_ok.add e
    rw [add_zero] at a
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) a
    simpa only [Pi.inf_apply, inf_eq_right.mpr (hp.anti _ _ hx hle n),
      dist_comm (s n) (P x' n)] using dist_inf_le_add (finish l n) (P x n) (s n) (P x' n)
  · intro y hy G d b hd h W go
    have vf := fun n => (hl.valid.rat n).visible
    have vz : ∀ n, Visible ((y ⊓ finish l) n) := fun _ => (hy _).inf (vf _)
    have eq := G.bar_eq_of_tendsto b vf (hp.cheap _ hx).visible
      (hl.finish_ok.mono_left G.ω_top) (hd.trans h)
    have leap := G.leap h vz hs.toCheap.visible (W := W) (by
      rw [← G.bar_eq_of_tendsto d c.visible hs.toCheap.visible (e.mono_left G.ω_top) hd]
      refine (G.π_mono h (inf_le_inf ?_ le_rfl)).trans (go _ _ hx hle hop hx')
      rw [← eq]
      exact G.bar_mono b vz vf (fun _ => inf_le_right))
    have old := hl.earned _ hy G hd h W go
    unfold rankLoss at *
    rw [tally_append,tally,tally,f,← inf_assoc]
    linarith only [leap,old]

lemma Stair.page (hp : Stair P) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ l, Page P t δ t l := by
  suffices aux : ∀ (n : ℕ) x, 0 ≤ x → x ≤ t → x ≤ n * δ → ∃ l, Page P t δ x l by
    obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
    exact aux n t ht le_rfl ((div_lt_iff₀ hδ).mp hn).le
  intro n
  induction n with
  | zero =>
    intro x hx _ h
    have : x = 0 := le_antisymm (by simpa using h) hx
    rw [this]
    refine ⟨[],by simp [Valid],by simp [finish,hp.zero],?_⟩
    intro y _ G d b hd h W _
    simp [rankLoss, tally, finish]
  | succ n ih =>
    intro x hx le h
    let y := min x (n * δ)
    have hy : 0 ≤ y := le_min hx (by positivity)
    obtain ⟨l,hl⟩ := ih y hy ((min_le_left ..).trans le) (min_le_right ..)
    refine add_page hp hl hy (min_le_left ..) ?_ le
    dsimp [y]
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right hδ.le) (by simpa [add_mul] using h)

lemma Stair.pay (hp : Stair P) (ht : 0 ≤ t) (hδ : 0 < δ)
    {cap : Cut X} (hc : Visible cap)
    (d loss : TimeAxis → ℝ)
    (di : Integrable d) (dc : HasCompactSupport d)
    (db : ∃ K, ∀ z, d z ≤ K)
    (li : Integrable loss) (lc : HasCompactSupport loss)
    (l0 : ∀ z, 0 ≤ loss z)
    (step : ∀ G : Germ, 0 < d G.θ →
      ∃ (b : ℝ) (h : d G.θ ≤ b) (W : G.Stage b X),
        Bridges P t δ G h W ∧ dirDist (G.bar b (fun _ => cap)) W ≤ loss G.θ) :
    Pay cap (∫ z, d z) (P t) (∫ z, loss z) := by
  obtain ⟨K,hK⟩ := db
  obtain ⟨l,hl⟩ := hp.page ht hδ
  refine Pay.of_ticket ⟨hl.valid,?_⟩ hl.finish_ok
  intro y ry le ω _
  refine ⟨fun z => d z * rankLoss ω l y - loss z, (di.mul_const _).sub li,
    (dc.mul_right).sub lc, ?_, ?_⟩
  · rw [integral_sub (di.mul_const _) li, integral_mul_const]
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop K] with B hB h G eω
  have hy := fun n => (ry n).visible
  rw [← eω]
  rcases le_or_gt (d G.θ) 0 with dn|dp
  · exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg dn (rankLoss_nonneg ..)).trans
      (l0 _))).trans (G.tally_nonneg hB hl.valid hy)
  obtain ⟨b,m,W,bg,bd⟩ := step G dp
  rw [sub_le_iff_le_add]
  refine (hl.earned _ hy G dp.le m W bg).trans ((sub_le_self _ (dirDist_nonneg ..)).trans
    (add_le_add (G.tally_mono ((hK _).trans h) dp.le hl.valid hy)
      ((dirDist_mono (G.bar_mono b hy (fun _ => hc) le) le_rfl).trans bd)))

end Ledger
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
