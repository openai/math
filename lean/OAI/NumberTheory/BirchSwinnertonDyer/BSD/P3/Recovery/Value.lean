module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests

/-!
# Values at raw slots

Element chases done in Pro using its Freyd-Mitchell "elements", also
for the constant objects such as single-star slots. Helpers for
movement, coefficient action, wire and depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Context} {n n' n'' : Node}

/-- Values at a raw slot. -/
abbrev Val (D : Sheet C) (a : Wheel C n) (M : FAb) :=
  PEl ((D.V a).obj M)

/-- Wire values. -/
abbrev Thread (D : Sheet C) (M : FAb) :=
  PEl (D.W.obj M.obj)

variable {D E H : Sheet C} {B : Block C} {M N : FAb}

section
variable {a b c : Wheel C n}

/-- Coefficient action. -/
def coeff (f : M ⟶ N) : Val D a M →ₗ[R (Book C)] Val D a N :=
  pap ((D.V a).map f)

/-- Restrict. -/
def step (e : a ≤ b) : Val D a M →ₗ[R (Book C)] Val D b M :=
  pap ((move (a:=a) (b:=b) le_rfl le_rfl e).app M)

/-- Sheet increase. -/
def grow (h : D ≤ E) : Val D a M →ₗ[R (Book C)] Val E a M :=
  pap ((move h le_rfl (le_refl a.val)).app M)

/-- Node change. -/
def send (h : n ≤ n') : Val D a M →ₗ[R (Book C)] Val D (a.up h) M :=
  pap ((move (a:=a) (b:=a.up h) le_rfl h le_rfl).app M)

def dye (f : M ⟶ N) : Thread D M →ₗ[R (Book C)] Thread D N :=
  pap (D.W.map f.hom)

def stretch (h : D ≤ E) : Thread D M →ₗ[R (Book C)] Thread E M :=
  pap ((Sheet.inc h).app M.obj)

def tap (a : Wheel C n) : Thread D M →ₗ[R (Book C)] Val D a M :=
  pap (D.tap a M)

variable (x : Val D a M)

@[simp] lemma step_rfl : step le_rfl x = x := by simp [step]

lemma step_step (e : a ≤ b) (e' : b ≤ c) :
    step e' (step e x) = step (e.trans e') x := by
  unfold step
  rw [← pap_comp, ← NatTrans.comp_app, move_move]

@[simp] lemma grow_rfl : grow le_rfl x = x := by simp [grow]

lemma grow_grow (h : D ≤ E) (k : E ≤ H) :
    grow k (grow h x) = grow (h.trans k) x := by
  unfold grow
  rw [← pap_comp, ← NatTrans.comp_app, move_move]

lemma step_grow (h : D ≤ E) (e : a ≤ b) :
    step e (grow h x) = grow h (step e x) := by
  unfold step grow
  simp_rw [← pap_comp, ← NatTrans.comp_app, move_move]

lemma step_send (h : n ≤ n') (e : a ≤ b) :
    step (show a.up h ≤ b.up h from e) (send h x) = send h (step e x) := by
  unfold step send
  simp_rw [← pap_comp, ← NatTrans.comp_app, move_move]

lemma grow_send (k : D ≤ E) (h : n ≤ n') :
    grow k (send h x) = send h (grow k x) := by
  unfold grow send
  simp_rw [← pap_comp, ← NatTrans.comp_app, move_move]

@[simp] lemma coeff_id : coeff (𝟙 M) x = x := by simp [coeff]

lemma coeff_step (f : M ⟶ N) (e : a ≤ b) :
    coeff f (step e x) = step e (coeff f x) := by
  rw [coeff, step, ← pap_comp, ← NatTrans.naturality, pap_comp]; rfl

lemma coeff_send (f : M ⟶ N) (h : n ≤ n') :
    coeff f (send h x) = send h (coeff f x) := by
  rw [coeff, send, ← pap_comp, ← NatTrans.naturality, pap_comp]; rfl

lemma coeff_grow (f : M ⟶ N) (h : D ≤ E) :
    coeff f (grow h x) = grow h (coeff f x) := by
  rw [coeff, grow, ← pap_comp, ← NatTrans.naturality, pap_comp]; rfl

lemma send_eq (h : n ≤ n') : send h x = pap (Node.jump _ h) x := by
  rw [send,move_up]; rfl

lemma send_injective (h : n ≤ n') :
    Function.Injective (send h (D:=D) (a:=a) (M:=M)) := by
  intro x y e
  rw [send_eq,send_eq] at e
  exact injective_pap _ e

lemma grow_injective (h : D ≤ E) (pin : ∀ i, (E i - D i).IsPin) :
    Function.Injective (grow h (a:=a) (M:=M)) := by
  have := mono_move h a (fun i _ => pin i) M
  exact injective_pap _

variable (y : Thread D M)

@[simp] lemma step_tap (e : a ≤ b) : step e (tap a y) = tap b y := by
  rw [step,tap, ← pap_comp, Sheet.tap_move, Sheet.inc_refl,NatTrans.id_app, Category.id_comp, tap]

@[simp] lemma grow_tap (h : D ≤ E) : grow h (tap a y) = tap a (stretch h y) := by
  rw [grow,tap, ← pap_comp, Sheet.tap_move,pap_comp]; rfl

@[simp] lemma send_tap (h : n ≤ n') : send h (tap a y) = tap (a.up h) y := by
  rw [send,tap, ← pap_comp, Sheet.tap_move, Sheet.inc_refl,NatTrans.id_app, Category.id_comp, tap]

@[simp] lemma coeff_tap (f : M ⟶ N) : coeff f (tap a y) = tap a (dye f y) := by
  rw [coeff,tap,← pap_comp,← Sheet.map_tap, pap_comp]; rfl

end

variable {v : Place ℚ} {F : Level} {γ : F.G} {w p q : Window}

section

variable {a b : Wheel C (.laur v)}
variable {r s t : ℝ} {x y : Val D a M}

abbrev band (D : Sheet C) (a : Wheel C (.laur v)) (M : FAb) :=
  (D.wide a.val M).band v

def Deep (s : ℝ) (x : Val D a M) : Prop := x ∈ asP (D.depth a M s)

lemma deep_zero : Deep s (0 : Val D a M) := Submodule.zero_mem _

lemma Deep.add (h : Deep s x) (k : Deep s y) : Deep s (x+y) :=
  Submodule.add_mem _ h k

lemma Deep.sub (h : Deep s x) (k : Deep s y) : Deep s (x-y) :=
  Submodule.sub_mem _ h k

lemma Deep.neg (h : Deep s x) : Deep s (-x) :=
  Submodule.neg_mem _ h

lemma Deep.weaken (h : Deep s x) (e : r ≤ s) : Deep r x :=
  asP_le.mpr (D.depth_antitone a M e) h

lemma Deep.coeff (h : Deep s x) (f : M ⟶ N) : Deep s (coeff f x) := by
  rw [Deep,Recovery.coeff, ← asP_pull]
  exact asP_le.mpr (D.depth_coeff a f s) h

lemma Deep.step (h : Deep 0 x) (e : a ≤ b) : Deep 0 (step e x) := by
  rw [Deep,Recovery.step, ← asP_pull]
  exact asP_le.mpr (depth_move _ _ _ _ _
    ((Raw.Pass.ofWheel (a:=a) (b:=b) le_rfl e).integral _ _ (by simp))) h

lemma Deep.same (h : Deep s x) (e : a ≤ b) (r : a.val.root = b.val.root) :
    Deep s (Recovery.step e x) := by
  rw [Deep,Recovery.step, ← asP_pull]
  exact asP_le.mpr (depth_same _ _ r _ le_rfl) h

lemma Deep.grow (h : Deep s x) (d : D ≤ E) : Deep s (grow d x) := by
  rw [Deep,Recovery.grow, ← asP_pull]
  exact asP_le.mpr (depth_same _ _ rfl _ le_rfl) h

lemma Deep.reg_grow (h : Deep (-s) x) (d : D ≤ E)
    (pin : D a.val.root + s • Pole.atBase v ≤ E a.val.root) :
    Deep 0 (Recovery.grow d x) := by
  rw [Deep,Recovery.grow, ← asP_pull, ← neg_add_cancel s]
  exact asP_le.mpr (depth_move _ _ _ _ _ (allows_of_pin d a.valid M pin _)) h

lemma deep_reflect {i} (ha : Planted D.width i a.val b.val)
    (h : Deep s (step (show a ≤ b from ha.le) x)) :
    Deep s x := by
  rw [Deep,step, ← asP_pull, move_app] at h
  exact asP_le.mpr (D.depth_planted ha a.valid b.valid M v s).le h

lemma Deep.pole (h : Deep (-s) x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (pass : Pass v γ w s t)
    (e : a ≤ b) (ne : a.val.root ≠ b.val.root)
    (wind : b.val.spoke a.val.root = Spoke.single F γ w) :
    Deep (-t) (Recovery.step e x) := by
  rw [Deep,Recovery.step, ← asP_pull]
  refine asP_le.mpr (depth_move _ _ _ _ _
    ((Raw.Pass.ofWheel (a:=a) (b:=b) le_rfl e).allows_pole M ne hs ht ?_)) h
  rw [wind]
  exact pass

lemma Deep.contact (h : Deep t x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (pass : Pass v γ⁻¹ w.transpose s t)
    (e : a ≤ b) (ne : a.val.root ≠ b.val.root)
    (wind : b.val.spoke a.val.root = Spoke.single F γ w) :
    Deep s (Recovery.step e x) := by
  rw [Deep,Recovery.step, ← asP_pull]
  refine asP_le.mpr (depth_move _ _ _ _ _
    ((Raw.Pass.ofWheel (a:=a) (b:=b) le_rfl e).allows_depth M ne ht hs ?_)) h
  rw [wind, ← Spoke.profile_transpose, Spoke.transpose_single]
  exact pass
  exact Spoke.valid_single

lemma injective_step_local {i} (ha : Planted D.width i a.val b.val) :
    Function.Injective (step (show a ≤ b from ha.le) (D:=D) (M:=M)) := by
  rw [step, ← mono_iff_pel]
  apply Preadditive.mono_of_cancel_zero
  intro T f e
  apply Wide.Band.zero_of_dark
  intro s x
  apply deep_reflect ha
  rw [step, ← pap_comp, e, pap_zero]
  exact deep_zero

end

lemma injective_step {i} {a b : Wheel C n} (ha : Planted D.width i a.val b.val) :
    Function.Injective (step (show a ≤ b from ha.le) (D:=D) (M:=M)) := by
  have : ∃ v, n ≤ .laur v := by
    cases n
    · exact ⟨Classical.ofNonempty,Node.toLaur ..⟩
    · exact ⟨_,le_rfl⟩
    · exact ⟨_,Node.incl _⟩
  obtain ⟨v,h⟩ := this
  intro x y eq
  apply send_injective h
  apply injective_step_local (a:=a.up h) (b:=b.up h) ha
  rw [step_send (e:=ha.le),step_send (e:=ha.le),eq]

/-! ## Edge geometry -/

section
variable {i j k : ℝ} {x y : Spoke} {bw : ℝ → ℝ}

lemma planted_edge (ij : i ≠ j) (h : bw j < x.mass) :
    Planted bw j (Aster.single i) (edge i j x) :=
  ⟨by simpa [Aster.single] using ij.symm, Finset.pair_comm .., rfl,
    by simp [Aster.single,Aster.Leaf], h⟩

lemma planted_right (ij : i ≠ j) (jk : j ≠ k) (h : bw j < x.mass) :
    Planted bw j (edge i k y) (triangle i j k x y) := by
  refine ⟨by simp [ij.symm,jk],Finset.insert_comm ..,rfl,?_,?_⟩
  · intro l hl; rw [(edge_leaf.mp hl).1]; simp
  · simpa [Aster.spoke,jk]

lemma refill_edge (ij : i ≠ j) : Refill j (edge i j x) (edge i j y) :=
  ⟨edge_leaf.mpr ⟨rfl,ij⟩,rfl,rfl,fun _ hl ne => (ne (edge_leaf.mp hl).1).elim⟩

end

lemma different {i j : B.J} (h : i ≠ j) : i.val ≠ j.val := fun e => h (Subtype.ext e)


section
variable {i j : B.J}

lemma toe (see : Sees n F) (j : B.J) (γ : F.G) (s : Short n w) :
    B.vertex i ≤ B.arc i j see γ s := edge_root_le

lemma tip {see : Sees n F} {s : Short n w} (ij : i ≠ j) :
    B.vertex j ≤ B.arc i j see γ s := edge_leaf_le (different ij)

lemma ltoe (j : B.J) (γ : F.G) (w : Window) :
    B.vertex (n:=.laur v) i ≤ B.localArc i j γ w := edge_root_le

lemma trim {see : Sees n F} {s : Short n q} {s' : Short n p} (h : p ≤ q) :
    B.arc i j see γ s ≤ B.arc i j see γ s' :=
  edge_anti (Spoke.single_mono h)

lemma flip {see : Sees n F} {s : Short n p} {s' : Short n p.transpose}
    (ij : i ≠ j) : B.arc i j see γ s ≤ B.arc j i see γ⁻¹ s' := by
  have h := edge_le_reverse (different ij) (u:=Spoke.single F γ p)
  rw [Spoke.transpose_single] at h
  exact h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
