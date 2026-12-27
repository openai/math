module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Board

/-!
# Finite packing of ordinary sectors

At each cell of a finite phase grid we can pick its own signed seam.
The resulting family of direct sums over all windows remains an exact
window system, by reassembly in the constant-seam case. At shift zero we
recover the original system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits
open MeasureTheory Filter

namespace BSD.P3.Timepiece.Escapement

namespace House
open SharedCat P2 Ramp
open scoped Cut
variable {p : Nat.Primes} {I : Type}

structure Gate (p : Nat.Primes) (I : Type) where
  i : I
  j : I
  X : Fob p
  Y : Fob p
  U : Set (Phase p)
  V : Set (Phase p)
  lu : MeasurableSet U
  lv : MeasurableSet V
  s : Quad → State p I
  board : Board s i j (Duration.cut U X.rate) (Duration.cut V Y.rate)
  live : ∀ Q, (s Q).AllLive

structure Buckets (p : Nat.Primes) where
  ix : Type
  [finite : Fintype ix]
  bin : ix → Set (Phase p)
  curtain : Curtain bin

attribute [instance] Buckets.finite

structure Grid (p : Nat.Primes) where
  west : Buckets p
  east : Buckets p

abbrev Grid.Cell (g : Grid p) := g.west.ix × g.east.ix

lemma Buckets.total (b : Buckets p) {U : Set (Phase p)} (hU : MeasurableSet U) (X : Fob p) :
    ∑ a, mass (Duration.cut (U ∩ b.bin a) X.rate) = mass (Duration.cut U X.rate) := by
  simp_rw [X.mass_cut_rate (hU.inter (b.curtain.measurable _))]
  rw [X.mass_cut_rate hU, ← integral_iUnion_fintype,
    ← inter_iUnion, b.curtain.cover, inter_univ]
  · exact fun _ => hU.inter (b.curtain.measurable _)
  · exact fun _ _ h => (b.curtain.disjoint h).mono inter_subset_right inter_subset_right
  · exact fun _ => (X.dot_memLp.integrable le_top).integrableOn

private lemma cut_rate {U V : Set (Phase p)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (a : ℝ) (d : Duration p) :
    Duration.cut V (a • Duration.cut U d) = a • Duration.cut (U ∩ V) d := by
  rw [inter_comm,Duration.cut_inter hV hU]
  generalize Duration.cut U d = z
  apply Lp.ext
  filter_upwards [Duration.cut_ae hV (a • z), Duration.cut_ae hV z, Lp.coeFn_smul a z,
    Lp.coeFn_smul a (Duration.cut V z)] with φ h k e r
  rw [h, r, Pi.smul_apply, k]
  by_cases u : φ ∈ V
  · rw [indicator_of_mem u, indicator_of_mem u]; exact e
  · simp [u]

namespace Gate

variable (G : Gate p I) (g : Grid p)

def wx (k : g.Cell) := Duration.cut (G.U ∩ g.west.bin k.1) G.X.rate
def wy (k : g.Cell) := Duration.cut (G.V ∩ g.east.bin k.2) G.Y.rate

def shifted (E : Seam) (Q : Quad) := (G.s Q).bend G.i G.j E

lemma shifted_board (E : Seam) :
    Board (G.shifted E) G.i G.j (Duration.cut G.U G.X.rate) (Duration.cut G.V G.Y.rate) :=
  ⟨G.board.ne, G.board.nonneg_x, G.board.nonneg_y, G.board.live_i, G.board.live_j,
   G.board.depth_i, G.board.depth_j, G.board.pole_i, G.board.pole_j, fun Q Q' => by
    simp [shifted, State.seam_bend, G.live _ _, G.board.seam Q Q'], G.board.rim⟩

section
variable [DecidableEq I]

/-- Cell state. -/
def cabin (k : g.Cell) (E : Seam) (Q : Quad) :=
  ((G.s Q).pane G.i G.j (g.west.bin k.1) (g.east.bin k.2)).bend G.i G.j E

lemma cabin_pane (k E Q) :
    G.cabin g k E Q = (G.shifted E Q).pane G.i G.j (g.west.bin k.1) (g.east.bin k.2) :=
  State.bend_pane ..

lemma cabin_le (k E Q) : G.cabin g k E Q ≤ G.shifted E Q := by
  rw [cabin_pane]; apply State.pane_le

lemma cabin_scene (k E Q) :
    Scene (G.cabin g k E Q) G.i G.j (g.west.bin k.1) (g.east.bin k.2) :=
  ((G.s Q).scene G.board.ne (G.live _) (g.west.curtain.measurable _) (g.east.curtain.measurable _)).bend _

lemma cabin_left (k E Q) :
    ((G.cabin g k E Q).rim G.i).depth = Q.x.w • G.wx g k := by
  rw [cabin, State.rim_bend, State.depth_pane_left _ _ _ G.board.ne (G.live _),
    G.board.depth_i, cut_rate G.lu (g.west.curtain.measurable _), wx]

lemma cabin_right (k E Q) :
    ((G.cabin g k E Q).rim G.j).depth = Q.y.w • G.wy g k := by
  rw [cabin, State.rim_bend, State.depth_pane_right _ _ _ G.board.ne (G.live _),
    G.board.depth_j, cut_rate G.lv (g.east.curtain.measurable _), wy]

lemma cabin_anti (k E) : Antitone (G.cabin g k E) := by
  intro Q Q' h
  rw [cabin_pane,cabin_pane]
  exact State.pane_mono (g.west.curtain.measurable _) (g.east.curtain.measurable _)
    ((G.shifted_board E).antitone h) (G.live _)

lemma cabin_mono (k) {E F} (h : E ≤ F) (Q) : G.cabin g k E Q ≤ G.cabin g k F Q :=
  State.mono_bend _ _ _ h

end

section
variable [Fintype I] [DecidableEq I] (R : Realization) (c : Nat.Primes) (n : ℕ)

abbrev density : ℝ := G.board.factor R c n

def spectators : ℝ :=
  price R c n I * ∏ r ∈ (Finset.univ.erase G.i).erase G.j, ((G.s Board.tiny).rim r).wd

def share (k : g.Cell) : ℝ :=
  G.spectators R c n * (mass (G.wx g k) * mass (G.wy g k))

lemma spectators_nonneg : 0 ≤ G.spectators R c n :=
  mul_nonneg (price_nonneg ..) (Finset.prod_nonneg fun _ _ => Rim.wd_nonneg _)

lemma spectators_eq (k E Q) : G.spectators R c n =
    price R c n I * ∏ r ∈ (Finset.univ.erase G.i).erase G.j, ((G.cabin g k E Q).rim r).wd := by
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun r hr => ?_)
  simp only [Finset.mem_erase] at hr
  rw [cabin,State.rim_bend,State.rim_pane _ _ _ _ _ hr.2.1 hr.1,
    G.board.rim hr.2.1 hr.1 Board.tiny Q]

lemma sum_share : ∑ k, G.share g R c n k = G.density R c n := by
  unfold share wx wy
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  dsimp only
  rw [← Fintype.sum_mul_sum,g.west.total G.lu,g.east.total G.lv]
  rfl

end

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

/-- Finite packing. -/
def pack (D : g.Cell → Seam) : WSys (Cinema R) where
  obj Q := ⨁ fun k => A.obj B (G.cabin g k (D k) Q)
  arr h := biproduct.map fun k => A.arr B (G.cabin_anti g k (D k) h)
  arr_id Q := by apply biproduct.hom_ext'; simp
  arr_comp h k := by apply biproduct.hom_ext'; simp [A.arr_comp_assoc]

lemma len_cabin (k E Q) :
    len (A.obj B (G.cabin g k E Q)) = G.share g R c n k * Q.x.w * Q.y.w := by
  have hl := (G.cabin_scene g k E Q).live
  rw [A.len_obj, ← Finset.univ.mul_prod_erase _ (Finset.mem_univ G.i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨G.board.ne.symm, Finset.mem_univ G.j⟩),
    Rim.wd_live _ (hl G.i), Rim.wd_live _ (hl G.j), cabin_left, cabin_right,
    Duration.mass_smul, Duration.mass_smul, share, spectators_eq G g R c n k E Q]
  ring

lemma len_pack (D Q) :
    len ((G.pack g A B D).obj Q) = G.density R c n * Q.x.w * Q.y.w := by
  simp only [pack,len_biproduct,G.len_cabin,← Finset.sum_mul,G.sum_share]

def inj (D Q k) :
    A.obj B (G.cabin g k (D k) Q) ⟶ (G.pack g A B D).obj Q :=
  biproduct.ι (fun k => A.obj B (G.cabin g k (D k) Q)) k

variable {D : g.Cell → Seam} {P Q : Quad} {s t : State p I}

@[reassoc] lemma inj_pack (D) (h : P ≤ Q) (k) :
    G.inj g A B D Q k ≫ (G.pack g A B D).arr h =
      A.arr B (G.cabin_anti g k (D k) h) ≫ G.inj g A B D P k :=
  biproduct.ι_map (fun k => A.arr B (G.cabin_anti g k (D k) h)) k

lemma inj_ext {T : Cinema R} {f f' : (G.pack g A B D).obj Q ⟶ T}
    (h : ∀ k, G.inj g A B D Q k ≫ f = G.inj g A B D Q k ≫ f') : f = f' :=
  biproduct.hom_ext' f f' h

def assemble (D Q) (h : ∀ k, G.cabin g k (D k) Q ≤ s) :
    (G.pack g A B D).obj Q ⟶ A.obj B s :=
  biproduct.desc (fun k => A.arr B (h k))

@[reassoc]
lemma inj_assemble (h : ∀ k, G.cabin g k (D k) Q ≤ s) (k) :
    G.inj g A B D Q k ≫ G.assemble g A B D Q h = A.arr B (h k) :=
  biproduct.ι_desc _ _

lemma pack_assemble (l : P ≤ Q)
    (h : ∀ k, G.cabin g k (D k) Q ≤ s)
    (h' : ∀ k, G.cabin g k (D k) P ≤ t) (a : s ≤ t) :
    (G.pack g A B D).arr l ≫ G.assemble g A B D P h' =
      G.assemble g A B D Q h ≫ A.arr B a :=
  G.inj_ext g A B fun k => by rw [inj_pack_assoc,inj_assemble,inj_assemble_assoc,A.arr_comp,A.arr_comp]

instance uniform (E : Seam) (Q : Quad) :
    IsIso (G.assemble g A B (fun _ => E) Q (fun k => G.cabin_le g k E Q)) := by
  have : Epi (G.assemble g A B (fun _ => E) Q (fun k => G.cabin_le g k E Q)) := by
    rw [← Subobject.image_eq_top_iff, ← top_le_iff]
    refine A.pane_cover B (show (G.shifted E Q).Live G.i from G.live Q _)
      (show (G.shifted E Q).Live G.j from G.live Q _)
      g.west.curtain g.east.curtain fun j k => ?_
    refine (A.ran_mono B _ (G.cabin_le g (j,k) E Q) (G.cabin_pane ..).ge).trans ?_
    rw [← G.inj_assemble g A B (D := fun _ => E) (fun a => G.cabin_le g a E Q) (j,k)]
    apply imageSubobject_comp_le
  apply isIso_of_epi_of_len_le
  rw [len_pack,A.board_length B (G.shifted_board E)]
  exact le_rfl

lemma assemble_iso (E : Seam) (d : D = fun _ => E) (hs : s = G.shifted E Q)
    (h : ∀ k, G.cabin g k (D k) Q ≤ s) :
    IsIso (G.assemble g A B D Q h) := by
  subst s D; infer_instance

private lemma uniform_arr (E : Seam) (h : P ≤ Q) :
    (G.pack g A B (fun _ => E)).arr h =
    G.assemble g A B (fun _ => E) Q (fun k => G.cabin_le g k E Q) ≫
    A.arr B ((G.shifted_board E).antitone h) ≫
    inv (G.assemble g A B (fun _ => E) P (fun k => G.cabin_le g k E P)) := by
  rw [← Category.assoc, ← G.pack_assemble g A B h _ (fun k => G.cabin_le g k E P),
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private lemma component_epi {C : Type*} [Category* C] [Abelian C]
    {J : Type} [Finite J] {X Y : J → C} (f : ∀ j, X j ⟶ Y j)
    (h : Epi (biproduct.map f)) (j : J) : Epi (f j) := by
  have : Epi (biproduct.π X j ≫ f j) := by rw [← biproduct.map_π]; infer_instance
  exact epi_of_epi (biproduct.π X j) _

private lemma component_mono {C : Type*} [Category* C] [Abelian C]
    {J : Type} [Finite J] {X Y : J → C} (f : ∀ j, X j ⟶ Y j)
    (h : Mono (biproduct.map f)) (j : J) : Mono (f j) := by
  have : Mono (f j ≫ biproduct.ι Y j) := by rw [← biproduct.ι_map]; infer_instance
  exact mono_of_mono _ (biproduct.ι Y j)

lemma pack_exact (D) : (G.pack g A B D).Exact (G.density R c n) where
  nonneg := G.board.factor_nonneg ..
  length := G.len_pack g A B _
  pre h := by
    have uni (E) : Epi ((G.pack g A B (fun _ => E)).arr h.le) := by
      have : Epi (A.arr B ((G.shifted_board E).antitone h.le)) :=
        (A.windows_exact B (G.shifted_board E)).pre h
      rw [G.uniform_arr]
      infer_instance
    have : ∀ k, Epi (A.arr B (G.cabin_anti g k (D k) h.le)) := fun k =>
      component_epi (fun a => A.arr B (G.cabin_anti g a (D k) h.le)) (uni (D k)) k
    change Epi (biproduct.map fun k => A.arr B (G.cabin_anti g k (D k) h.le))
    infer_instance
  suf h := by
    have uni (E) : Mono ((G.pack g A B (fun _ => E)).arr h.le) := by
      have : Mono (A.arr B ((G.shifted_board E).antitone h.le)) :=
        (A.windows_exact B (G.shifted_board E)).suf h
      rw [G.uniform_arr]
      infer_instance
    have : ∀ k, Mono (A.arr B (G.cabin_anti g k (D k) h.le)) := fun k =>
      component_mono (fun a => A.arr B (G.cabin_anti g a (D k) h.le)) (uni (D k)) k
    change Mono (biproduct.map fun k => A.arr B (G.cabin_anti g k (D k) h.le))
    infer_instance

end Gate
end House
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
