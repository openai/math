module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Shift


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


section

variable {ι : Type*} {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  {f g : ι → L} {a b z x y : L}

theorem dirDist_disjoint (d : Disjoint a b) : dirDist a b = size a := by
  rw [dirDist,d.eq_bot,size_bot,sub_zero]

theorem size_join (d : Disjoint a b) : size (a ⊔ b) = size b + size a := by
  rw [← size_add_dirDist, dirDist_disjoint d]

theorem join_meet (d : Disjoint a z) (hx : x ≤ a) (hy : y ≤ a) :
    (x ⊔ z) ⊓ (y ⊔ z) = x ⊓ y ⊔ z := by
  have e := size_inf_add_size_sup (x ⊔ z) (y ⊔ z)
  rw [sup_sup_sup_comm, sup_idem, size_join (d.mono_left (sup_le hx hy)),
      size_join (d.mono_left hx), size_join (d.mono_left hy)] at e
  symm
  apply eq_of_le_of_size_eq (le_inf (sup_le_sup inf_le_left le_rfl)
    (sup_le_sup inf_le_right le_rfl))
  rw [size_join (d.mono_left (inf_le_left.trans hx))]
  linarith only [e,size_inf_add_size_sup x y]

theorem stats_join (d : Disjoint a z) (h : ∀ i, f i ≤ a) (t : LatTerm ι) :
    stats (fun i => f i ⊔ z) t = size z + stats f t := by
  have r := term_rel (fun x y => x ≤ a ∧ y = x ⊔ z)
    (by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨inf_le_left.trans hx,join_meet d hx hy⟩)
    (by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨sup_le hx hy,by ac_rfl⟩)
    (f := f) (g := fun i => f i ⊔ z) (fun i => ⟨h i,rfl⟩) t
  rw [stats,stats,r.2,size_join (d.mono_left r.1)]

theorem stats_compare {c : ℝ}
    (da : Disjoint a z) (db : Disjoint b z)
    (h : ∀ i, f i ≤ a) (k : ∀ i, g i ≤ b)
    (gap : ∀ i, dirDist (f i) (z ⊔ g i) ≤ c ∧ dirDist (g i) (z ⊔ f i) ≤ c) :
    StatsNear c (stats f) (stats g) := by
  intro t
  rw [← add_sub_add_left_eq_sub _ _ (size z),← stats_join da h,← stats_join db k]
  apply stats_near
  · intro i; rw [dirDist_sup_of_le _ le_sup_right,sup_comm]; exact (gap i).1
  · intro i; rw [dirDist_sup_of_le _ le_sup_right,sup_comm]; exact (gap i).2

/-- Directed gap modulo z contracts upon a map. -/
theorem dir_gap_push [Length C] {A B : C} (f : A ⟶ B)
    {Z : Subobject A} {W : Subobject B} (h : MapsTo f Z W)
    (X Y : Subobject A) :
    dirDist (push f X) (W ⊔ push f Y) ≤ dirDist X (Z ⊔ Y) := by
  refine (dirDist_mono le_rfl ?_).trans (dirDist_push_le f X (Z ⊔ Y))
  rw [push_sup]
  exact sup_le_sup h.push_le le_rfl

theorem dir_size_push [Length C] {A B : C} (f : A ⟶ B)
    {Z : Subobject A} {W : Subobject B} (h : MapsTo f Z W)
    (X : Subobject A) :
    dirDist (push f X) W ≤ dirDist X Z :=
  (dirDist_mono le_rfl h.push_le).trans (dirDist_push_le ..)

theorem dir_gap_triangle (z a b c : L) :
    dirDist a (z ⊔ c) ≤ dirDist a (z ⊔ b) + dirDist b (z ⊔ c) := by
  simpa only [sup_comm z b, dirDist_sup_of_le b (show z ≤ z ⊔ c from le_sup_left)]
    using dirDist_triangle a (z ⊔ b) (z ⊔ c)

/-- Legs are disjoint from the fog, and jointly use little more size. -/
structure CloseLegs (z a b : L) (δ u : ℝ) : Prop where
  left : Disjoint a z
  right : Disjoint b z
  cost : dirDist (a ⊔ b) z ≤ (1+δ) * u

namespace CloseLegs

variable {δ u : ℝ}

theorem symm (h : CloseLegs z a b δ u) : CloseLegs z b a δ u :=
  ⟨h.right,h.left,(sup_comm a b) ▸ h.cost⟩

theorem gap (h : CloseLegs z a b δ u) (hb : size b = u) :
    dirDist a (z ⊔ b) ≤ δ * u := by
  have g := h.cost
  rw [dirDist_sup,dirDist_disjoint h.right,hb,add_mul,one_mul] at g
  exact le_of_add_le_add_left g

end CloseLegs
end

variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {s t : SeamTuple I Seam}

theorem preLE {I : Type} [Finite I] {D E : I → Pole}
    (B : I → Pole) (h : D ≤ E) : B + D ≤ B + E :=
  add_le_add_right h _

theorem postLE {I : Type} [Finite I] {D E : I → Pole}
    (h : D ≤ E) (L : I → Pole) : D + L ≤ E + L :=
  add_le_add_left h _

variable {L R T : I → Pole}

/-- With base box B and ambient B+T, leg from translation L. -/
def leg (V : Net (I → Pole) C) (B : I → Pole) (h : L ≤ T) (s : SeamTuple I Seam) :
    Subobject (V.obj (B+T)) :=
  push (V.go (preLE B h)) (seamKernel V (B+L) s)

theorem leg_zero (V : Net (I → Pole) C) (B) (h : L ≤ T) :
    leg V B h 0 = imageSubobject (V.go (preLE B h)) := by
  rw [leg,seamKernel_zero,push_top]

theorem leg_same (V : Net (I → Pole) C) (B T) (s) :
    leg V B (le_refl T) s = seamKernel V (B+T) s := by
  rw [leg,V.go_refl,push_id]

theorem leg_disjoint (V : Net (I → Pole) C) (B) (h : L ≤ T) (s) {Y}
    (d : Disjoint (seamKernel V (B+L) s) (pull (V.go (preLE B h)) Y)) :
    Disjoint (leg V B h s) Y := by
  rw [leg,disjoint_iff,← push_inf_pull,d.eq_bot,push_bot]

def stampedLeg (V : Net (I → Pole) C) (B) (h : L ≤ T) (s : SeamTuple I Seam)
    (l : Letter I) : Subobject (V.obj (B+T)) :=
  push (V.go (preLE B h)) (seamKernel V (B+L) s ⊓ config V (B+L) l)

namespace stampedLeg

variable (V B)

theorem le (h : L ≤ T) (s l) : stampedLeg V B h s l ≤ leg V B h s :=
  push_mono _ inf_le_left

theorem top (h : L ≤ T) (s) : stampedLeg V B h s .top = leg V B h s := by
  simp [stampedLeg,config,leg]

theorem bot (h : L ≤ T) (s) : stampedLeg V B h s .bot = ⊥ := by
  simp [stampedLeg,config]

variable {V}

theorem stat (k : BoxLaw o V) (h : L ≤ T) (s) :
    stamp V s (B+L) = stats (stampedLeg V B h s) := by
  have := k.mono (preLE B h)
  exact stats_push (V.go (preLE B h)) (fun _ => rfl)

end stampedLeg

/-- Conditions on seam tuple and compensator in this comparison. -/
structure Ready (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C)
    (L : I → Pole) (s : SeamTuple I Seam) : Prop where
  nonneg : 0 ≤ s
  full : Full o c V s
  weight : ∀ i, mass (L i) = s.offset i

namespace Ready

theorem zero (m : Measured o c V) (w : ∀ i, mass (L i) = 0) :
    Ready o c V L 0 :=
  ⟨le_rfl, fun B => by simp [m.len_obj], fun i => by rw [SeamTuple.offset_zero, w]; rfl⟩

variable (l : Ready o c V L s)
include l

theorem leg_size (m : Measured o c V) (B) (h : L ≤ T) :
    size (leg V B h s) = c * vol o B := by
  have := m.box.mono (preLE B h)
  rw [leg,size_push_of_mono,l.full _]
  congr 1
  exact vol_congr fun i => by rw [Pi.add_apply,map_add,l.weight,Pi.sub_apply]; ring

theorem stamped_edge (m : Measured o c V) (B) (h : L ≤ T) {p} (i) (hp : 0 ≤ p) :
    stampedLeg V B h s (.edge i hp) =
      push (V.go (postLE (lower_le B i hp) T)) (leg V (lower B i p) h s) := by
  rw [stampedLeg,leg,config,cut,
      image_go_eq V (lower_add ..) (r := postLE (lower_le B i hp) L),
      ← l.full.push_kernel m l.nonneg,
      ← push_comp,← push_comp,V.go_go,V.go_go]

end Ready

def Letter.trim (B : I → Pole) : Letter I → I → Pole
  | .bot | .top => B
  | @Letter.edge _ i p _ => lower B i p

/-- Comparison of rank data on a region with error relative to length. -/
def NearRanks (o : I → ℝ) (c : ℝ) (D : (I → Pole) → Prop) (δ : ℝ) (R S : Ranks I) : Prop :=
  ∀ B, D B → ∀ {J : Type} (j : J → Letter I), (∀ k, D ((j k).trim B)) →
    StatsNear (δ * (c * vol o B)) (select j (R B)) (select j (S B))

namespace NearRanks

variable {D : (I → Pole) → Prop} {R S T : Ranks I} {δ ε : ℝ}

theorem symm {I : Type} [Finite I] {o : I → ℝ} {c : ℝ}
    {D : (I → Pole) → Prop} {R S : Ranks I} {δ : ℝ}
    (h : NearRanks o c D δ R S) : NearRanks o c D δ S R :=
  fun B g _ j e => (h B g j e).symm

theorem trans {I : Type} [Finite I] {o : I → ℝ} {c : ℝ}
    {D : (I → Pole) → Prop} {R S T : Ranks I} {δ ε : ℝ}
    (h : NearRanks o c D δ R S) (k : NearRanks o c D ε S T) :
    NearRanks o c D (δ+ε) R T := by
  intro B g _ j e
  rw [add_mul]
  exact (h B g j e).trans (k B g j e)

theorem mono (h : NearRanks o c D δ R S) (nc : 0 ≤ c) (le : δ ≤ ε) :
    NearRanks o c D ε R S :=
  fun B g _ j e => (h B g j e).mono
    (mul_le_mul_of_nonneg_right le (mul_nonneg nc (vol_nonneg ..)))

theorem narrow {I : Type} [Finite I] {o : I → ℝ} {c : ℝ}
    {D : (I → Pole) → Prop} {R S : Ranks I} {δ : ℝ}
    (h : NearRanks o c D δ R S) {D'} (le : ∀ B, D' B → D B) :
    NearRanks o c D' δ R S :=
  fun B g _ j e => h B (le _ g) j (fun k => le _ (e k))

end NearRanks

/-- Stamped ranks with translation. -/
def imprint (V : Net (I → Pole) C) (s : SeamTuple I Seam) (L : I → Pole) : Ranks I :=
  fun B => stamp V s (B+L)

omit [Abelian C] [Length C] [Length.Complete C] in
@[simp] theorem imprint_zero {I : Type} [Finite I] [Abelian C] [Length C] [Length.Complete C]
    (V : Net (I → Pole) C) : imprint V 0 0 = ranks V := by
  funext B; simp [imprint]

variable {G : (I → Pole) → Prop} {δ : ℝ}

/-- Comparison lemma. To get near ranks for all base boxes in region G
it suffices that in each corresponding ambient box B+T the two legs
are close. The fog must be compatible across boxes. -/
theorem nearRanks_of_close (m : Measured o c V) (pos : 0 ≤ δ)
    (l : Ready o c V L s) (r : Ready o c V R t)
    (p : L ≤ T) (q : R ≤ T)
    {fog : ∀ T, Subobject (V.obj T)}
    (nat : ∀ {B D} (h : B ≤ D), MapsTo (V.go h) (fog B) (fog D))
    (close : ∀ B, G B → CloseLegs (fog (B+T)) (leg V B p s) (leg V B q t) δ (c * vol o B)) :
    NearRanks o c G δ (imprint V s L) (imprint V t R) := by
  intro B g _ j e
  rw [imprint,imprint,stampedLeg.stat B m.box p, stampedLeg.stat B m.box q,
      select_stats,select_stats]
  apply stats_compare (close B g).left (close B g).right
    (fun _ => stampedLeg.le ..) (fun _ => stampedLeg.le ..)
  intro k; specialize e k
  cases h : j k <;> rw [h] at e
  · have z := mul_nonneg pos (mul_nonneg m.nonneg (vol_nonneg o B))
    simp [stampedLeg.bot,z]
  · rw [stampedLeg.top,stampedLeg.top]
    exact ⟨(close B g).gap (r.leg_size m B q), (close B g).symm.gap (l.leg_size m B p)⟩
  · rename_i i a ha
    have mono : δ * (c * vol o (lower B i a)) ≤ δ * (c * vol o B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (vol_mono (fun j => width_mono _ (lower_le B i ha j))) m.nonneg) pos
    have cl := close (lower B i a) e
    have f := nat (postLE (lower_le B i ha) T)
    rw [l.stamped_edge m, r.stamped_edge m]
    exact ⟨(dir_gap_push _ f ..).trans ((cl.gap (r.leg_size m _ q)).trans mono),
      (dir_gap_push _ f ..).trans ((cl.symm.gap (l.leg_size m _ p)).trans mono)⟩


/-! More gap accounting used below. -/

section

variable {X Y : C}

def codim (A : Subobject X) : ℝ := len X - size A

omit [Length.Complete C] in
theorem codim_anti [Length.Complete C] {X : C} {A B : Subobject X} (h : A ≤ B) :
    codim B ≤ codim A :=
  sub_le_sub_left (size_mono h) _

omit [Length.Complete C] in
theorem dir_codim [Length.Complete C] {X : C} (A : Subobject X) : dirDist ⊤ A = codim A := by
  rw [dirDist_top_left,size_top]; rfl

theorem dir_image (f : Y ⟶ X) (A : Subobject X) :
    dirDist (imageSubobject f) A = codim (pull f A) := by
  rw [← push_top,dirDist_push,dir_codim]

/-- Local cancellation in a cell step. In the upper vessel X,
divide out by K. Relative to the incoming vessel Y the quotient
grew by the codimension difference. Within J, the leftover
beyond the incoming part is smaller by codim(J ⊔ image). -/
theorem dir_remainder (f : Y ⟶ X) {K J : Subobject X} (h : K ≤ J) :
    dirDist J (K ⊔ push f (pull f J)) =
      codim K - codim (pull f K) - codim (J ⊔ imageSubobject f) := by
  rw [push_pull, ← sup_inf_assoc_of_le _ h, inf_comm, dirDist_inf_of_le _ le_rfl,
    ← dir_image,dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,
    ← sup_assoc,sup_eq_left.mpr h, sup_comm K,codim,codim]
  ring

omit [Length.Complete C] in
theorem dir_finset_inf [Length.Complete C] {X : C} {ι : Type*}
    (A : Subobject X) (B : ι → Subobject X) (u : Finset ι) :
    dirDist A (u.inf B) ≤ ∑ i ∈ u, dirDist A (B i) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | @insert i u h ih =>
    rw [Finset.inf_insert,Finset.sum_insert h,dirDist_inf]
    exact add_le_add le_rfl ((dirDist_mono inf_le_left le_rfl).trans ih)

/-- Subadditivity charge for a family of detectors. -/
theorem dir_sum {ι : Type*} [Fintype ι] {A Z : Subobject X} (B : ι → Subobject X)
    (detect : ∀ U : Subobject X, U ≤ A → (∀ i, U ≤ B i) → U ≤ Z) :
    dirDist A Z ≤ ∑ i, dirDist A (B i) := by
  refine le_trans (dirDist_mono le_rfl (detect _ inf_le_left (fun i => inf_le_right.trans
    (Finset.inf_le (f := B) (Finset.mem_univ i))))) ?_
  rw [dirDist_inf_of_le _ le_rfl]
  exact dir_finset_inf ..

end

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
