module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub

/-!
# Truncations of sheaves

The brutal `tail` and canonical `tau` on stalks define subsheaves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {x : X} {y : Y} {i j k : ℤ}
  {R S : Type} [CommRing R] [CommRing S]

/-- If all parts in a set of degrees vanish at x, the same holds near x.
Even for an infinite set, by joint boundedness. -/
theorem Good.vanish {s} (h : A.Good x s) (P : ℤ → Prop)
    (v : ∀ i, P i → (A.stalk x).part i (s x) = 0) :
    ∀ᶠ z in 𝓝 x, ∀ i, P i → (A.stalk z).part i (s z) = 0 := by
  obtain ⟨t, jt, _, e⟩ := h.joint
  obtain ⟨d, hd⟩ := DG.joint_iff.mp jt
  have v' : ∀ᶠ z in 𝓝 x, ∀ i : d, P i → (A.stalk z).part i (s z) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun p => (h.part _).eq_zero (v i p)
  filter_upwards [e, v'] with z ez vz i p
  by_cases hi : i ∈ d
  · exact vz ⟨i, hi⟩ p
  · rw [← ez]; exact hd i hi z

theorem Good.tail {s} (h : A.Good x s) (m : s x ∈ (A.stalk x).tail i) :
    ∀ᶠ z in 𝓝 x, s z ∈ (A.stalk z).tail i :=
  h.vanish (· < i) m

theorem Good.tau {s} (h : A.Good x s) (m : s x ∈ (A.stalk x).tau i) :
    ∀ᶠ z in 𝓝 x, s z ∈ (A.stalk z).tau i := by
  obtain ⟨v, c⟩ := DG.mem_tau_iff.mp m
  filter_upwards [h.vanish (· > i) v, (h.part _).cycle c] with z vz cz
  exact DG.mem_tau_iff.mpr ⟨vz, cz⟩

/-- Brutal truncation ≥ i, as a subsheaf. -/
@[instance_reducible] def tail (A : Sheaf X) (i : ℤ) : A.Sub where
  at_ x := (A.stalk x).tail i
  stable' h := h.tail

@[simp] theorem tail_apply (A : Sheaf X) (i x) : A.tail i x = (A.stalk x).tail i := rfl

instance [∀ x, Module R (A.stalk x)] [A.Linear R] : (A.tail i).Linear R :=
  ⟨by simp; intros; infer_instance⟩

theorem tail_anti (A : Sheaf X) : Antitone A.tail :=
  fun _ _ h _ => DG.tail_anti _ h

theorem le_tail {s : A.Sub} : s ≤ A.tail i ↔ s.sheaf.GE i :=
  forall_congr' fun _ => DG.le_tail

theorem ge_tail_sheaf (A : Sheaf X) (i) : (A.tail i).sheaf.GE i :=
  le_tail.mp le_rfl

theorem tail_eq_top : A.tail i = ⊤ ↔ A.GE i := by
  exact ⟨fun h x => DG.tail_eq_top.mp (congrArg (fun s : A.Sub => s x) h),
    fun h => Sub.ext fun x => DG.tail_eq_top.mpr (h x)⟩

theorem Map.maps_tail (u : A.Map f B k) (h : j ≤ i+k) :
    u.Maps (A.tail i) (B.tail j) :=
  fun y _ => (u y).mem_tail h

theorem Map.maps_tail₀ (u : A.Map f B) (i) :
    u.Maps (A.tail i) (B.tail i) :=
  u.maps_tail (by simp)

theorem Sub.comap_ι_tail (s : A.Sub) (i) :
    (A.tail i).comap s.ι = s.sheaf.tail i :=
  Sub.ext fun _ => DG.Sub.comap_ι_tail ..

def Map.tailMap (u : A.Map f B k) (i j : ℤ) (h : j ≤ i+k) :
    (A.tail i).sheaf.Map f (B.tail j).sheaf k :=
  u.subMap _ _ (u.maps_tail h)

def Map.tail (u : A.Map f B) (i : ℤ) :
    (A.tail i).sheaf.Map f (B.tail i).sheaf :=
  u.tailMap _ _ (by simp)

@[simp] theorem Map.coe_tailMap (u : A.Map f B k) (i j h y a) :
    ((u.tailMap i j h).getHere y a : B.stalk y) = u y a := rfl

@[simp] theorem Map.coe_tail (u : A.Map f B) (i y a) :
    ((u.tail i).getHere y a : B.stalk y) = u y a := rfl

section
variable [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
  [A.Linear R] [B.Linear S] {σ : R →+* S}

theorem Map.Semilinear.tailMap {u : A.Map f B k} (l : u.Semilinear σ) (i j h) :
    (u.tailMap i j h).Semilinear σ :=
  l.subMap _ _ _

theorem Map.Semilinear.tail {u : A.Map f B} (l : u.Semilinear σ) (i) :
    (u.tail i).Semilinear σ :=
  l.tailMap _ _ _

end

section
variable {C D : Sheaf X}

theorem Pair.maps_tail (p : A.Pair C D) (i j) :
    p.Maps (A.tail i) (C.tail j) (D.tail (i+j)) :=
  fun x _ ha _ => (p x).mem_tail ha

def Pair.tail (p : A.Pair C D) (i j) :
    (A.tail i).sheaf.Pair (C.tail j).sheaf (D.tail (i+j)).sheaf :=
  p.subPair _ _ _ (p.maps_tail i j)

@[simp] theorem Pair.coe_tail (p : A.Pair C D) (i j x a b) :
    (p.tail i j x a b : D.stalk x) = p x a b := rfl

theorem Pair.Bilinear.tail [∀ x, Module R (A.stalk x)]
    [∀ x, Module R (C.stalk x)] [∀ x, Module R (D.stalk x)]
    [A.Linear R] [C.Linear R] [D.Linear R]
    {p : A.Pair C D} (l : p.Bilinear R) (i j) :
    (p.tail i j).Bilinear R :=
  l.subPair _ _ _ _

end

/-- Canonical truncation ≤ i, as a subsheaf. -/
@[instance_reducible] def tau (A : Sheaf X) (i : ℤ) : A.Sub where
  at_ x := (A.stalk x).tau i
  stable' h := h.tau

@[simp] theorem tau_apply (A : Sheaf X) (i x) : A.tau i x = (A.stalk x).tau i := rfl

instance [∀ x, Module R (A.stalk x)] [A.Linear R] : (A.tau i).Linear R :=
  ⟨by simp; intros; infer_instance⟩

theorem tau_mono (A : Sheaf X) : Monotone A.tau :=
  fun _ _ h _ => DG.tau_mono _ h

theorem le_tau {s : A.Sub} : s ≤ A.tau i ↔ s.sheaf.LE i :=
  forall_congr' fun _ => DG.le_tau

theorem le_tau_sheaf (A : Sheaf X) (i) : (A.tau i).sheaf.LE i :=
  le_tau.mp le_rfl

theorem tau_eq_top : A.tau i = ⊤ ↔ A.LE i := by
  exact ⟨fun h x => DG.tau_eq_top.mp (congrArg (fun s : A.Sub => s x) h),
    fun h => Sub.ext fun x => DG.tau_eq_top.mpr (h x)⟩

theorem Map.maps_tau (u : A.Map f B k) (h : i+k ≤ j) :
    u.Maps (A.tau i) (B.tau j) :=
  fun y _ => (u y).mem_tau h

theorem Map.maps_tau₀ (u : A.Map f B) (i) :
    u.Maps (A.tau i) (B.tau i) :=
  u.maps_tau (by simp)

theorem Sub.comap_ι_tau (s : A.Sub) (i) :
    (A.tau i).comap s.ι = s.sheaf.tau i :=
  Sub.ext fun _ => DG.Sub.comap_ι_tau ..

def Map.tauMap (u : A.Map f B k) (i j : ℤ) (h : i+k ≤ j) :
    (A.tau i).sheaf.Map f (B.tau j).sheaf k :=
  u.subMap _ _ (u.maps_tau h)

def Map.tau (u : A.Map f B) (i : ℤ) :
    (A.tau i).sheaf.Map f (B.tau i).sheaf :=
  u.tauMap _ _ (by simp)

@[simp] theorem Map.coe_tauMap (u : A.Map f B k) (i j h y a) :
    ((u.tauMap i j h).getHere y a : B.stalk y) = u y a := rfl

@[simp] theorem Map.coe_tau (u : A.Map f B) (i y a) :
    ((u.tau i).getHere y a : B.stalk y) = u y a := rfl

section
variable [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
  [A.Linear R] [B.Linear S] {σ : R →+* S}

theorem Map.Semilinear.tauMap {u : A.Map f B k} (l : u.Semilinear σ) (i j h) :
    (u.tauMap i j h).Semilinear σ :=
  l.subMap _ _ _

theorem Map.Semilinear.tau {u : A.Map f B} (l : u.Semilinear σ) (i) :
    (u.tau i).Semilinear σ :=
  l.tauMap _ _ _

end

section
variable {C D : Sheaf X}

theorem Pair.maps_tau (p : A.Pair C D) (i j) :
    p.Maps (A.tau i) (C.tau j) (D.tau (i+j)) :=
  fun x _ ha _ => (p x).mem_tau ha

def Pair.tau (p : A.Pair C D) (i j) :
    (A.tau i).sheaf.Pair (C.tau j).sheaf (D.tau (i+j)).sheaf :=
  p.subPair _ _ _ (p.maps_tau i j)

@[simp] theorem Pair.coe_tau (p : A.Pair C D) (i j x a b) :
    (p.tau i j x a b : D.stalk x) = p x a b := rfl

theorem Pair.Bilinear.tau [∀ x, Module R (A.stalk x)]
    [∀ x, Module R (C.stalk x)] [∀ x, Module R (D.stalk x)]
    [A.Linear R] [C.Linear R] [D.Linear R]
    {p : A.Pair C D} (l : p.Bilinear R) (i j) :
    (p.tau i j).Bilinear R :=
  l.subPair _ _ _ _

end

theorem tail_eq_bot : A.tail i = ⊥ ↔ A.LE (i-1) := by
  rw [DFunLike.ext_iff]
  exact forall_congr' fun _ => DG.tail_eq_bot

theorem tau_eq_bot (h : A.GE (i+1)) : A.tau i = ⊥ :=
  Sub.ext fun x => DG.tau_eq_bot (h x)

theorem Map.map_tail (u : A.Map f B k) (h : i+k = j) :
    (A.tail i).map u = u.range ⊓ B.tail j :=
  Sub.ext fun y => (u y).map_tail h

theorem Map.map_tail_surj (u : A.Map f B k) (h : i+k = j) (s : u.Surjective) :
    (A.tail i).map u = B.tail j :=
  Sub.ext fun y => (u y).map_tail_surj h (s y)

theorem Map.Surjective.tailMap {u : A.Map f B k} (s : u.Surjective) (h : i+k = j) :
    (u.tailMap i j h.ge).Surjective := by
  intro y b
  obtain ⟨a, ma, e⟩ := (u.map_tail_surj h s).ge y b.prop
  exact ⟨⟨a, ma⟩, Sub.stalk_ext e⟩

theorem Map.Surjective.tail {u : A.Map f B} (s : u.Surjective) (i) :
    (u.tail i).Surjective :=
  s.tailMap (add_zero i)

theorem Map.Injective.tailMap {u : A.Map f B k} (s : u.Injective) (i j h) :
    (u.tailMap i j h).Injective :=
  fun y _ _ e => Sub.stalk_ext (s y (congrArg Subtype.val e))

theorem Map.Injective.tail {u : A.Map f B} (s : u.Injective) (i) :
    (u.tail i).Injective :=
  s.tailMap _ _ _

theorem Map.Bijective.tailMap {u : A.Map f B k} (s : u.Bijective) (h : i+k = j) :
    (u.tailMap i j h.ge).Bijective := by
  intro y
  refine ⟨s.injective.tailMap _ _ _ y, ?_⟩
  intro b
  obtain ⟨a, e⟩ := s.surjective y b
  have m := ((u y).mem_tail_iff (x := a) h (s.injective y)).mp (e.symm ▸ b.prop)
  exact ⟨⟨a, m⟩, Sub.stalk_ext e⟩

theorem Map.Bijective.tail {u : A.Map f B} (s : u.Bijective) (i) :
    (u.tail i).Bijective :=
  s.tailMap (add_zero i)

theorem Map.Injective.tauMap {u : A.Map f B k} (s : u.Injective) (i j h) :
    (u.tauMap i j h).Injective :=
  fun y _ _ e => Sub.stalk_ext (s y (congrArg Subtype.val e))

theorem Map.Injective.tau {u : A.Map f B} (s : u.Injective) (i) :
    (u.tau i).Injective :=
  s.tauMap _ _ _

theorem Map.Bijective.tauMap {u : A.Map f B k} (s : u.Bijective) (h : i+k = j) :
    (u.tauMap i j h.le).Bijective := by
  intro y
  refine ⟨s.injective.tauMap _ _ _ y, ?_⟩
  intro b
  obtain ⟨a, e⟩ := s.surjective y b
  have m := ((u y).mem_tau_iff (x := a) h (s.injective y)).mp (e.symm ▸ b.prop)
  exact ⟨⟨a, m⟩, Sub.stalk_ext e⟩

theorem Map.Bijective.tau {u : A.Map f B} (s : u.Bijective) (i) :
    (u.tau i).Bijective :=
  s.tauMap (add_zero i)

@[simp] theorem pull_tail (A : Sheaf X) (i) (f : CMap Y X) :
    (A.tail i).pull f = (A.pull f).tail i := rfl

theorem Γ.mem_tail {s : A.Γ} :
    s ∈ A.Γ.tail i ↔ ∀ x, s x ∈ (A.stalk x).tail i := by
  refine ⟨fun h x => (A.eval x).mem_tail₀ h, fun h j hj => ?_⟩
  exact ext fun x => h x j hj

@[simp] theorem Γ_tail (A : Sheaf X) (i) : (A.tail i).Γ = A.Γ.tail i :=
  DG.Sub.ext fun _ => Γ.mem_tail.symm

@[simp] theorem ΓOn_tail (A : Sheaf X) (i) (U : Set X) :
    (A.tail i).ΓOn U = (A.ΓOn U).tail i :=
  Γ_tail _ _

@[simp] theorem pull_tau (A : Sheaf X) (i) (f : CMap Y X) :
    (A.tau i).pull f = (A.pull f).tau i := rfl

theorem Γ.mem_tau {s : A.Γ} :
    s ∈ A.Γ.tau i ↔ ∀ x, s x ∈ (A.stalk x).tau i := by
  refine ⟨fun h x => (A.eval x).mem_tau₀ h, fun h j hj => ?_⟩
  exact ⟨ext fun x => (h x j hj).1, ext fun x => (h x j hj).2⟩

@[simp] theorem Γ_tau (A : Sheaf X) (i) : (A.tau i).Γ = A.Γ.tau i :=
  DG.Sub.ext fun _ => Γ.mem_tau.symm

@[simp] theorem ΓOn_tau (A : Sheaf X) (i) (U : Set X) :
    (A.tau i).ΓOn U = (A.ΓOn U).tau i :=
  Γ_tau _ _

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
