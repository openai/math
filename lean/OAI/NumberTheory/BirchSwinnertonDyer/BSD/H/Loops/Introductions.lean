module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice

/-!
# Single-letter loops and earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open Set _root_.Filter Filter Topology Approx

variable {ι κ K D E : Type} [NormedField K]

/-- The region of radius `u` in the base. -/
def region (u : ℝ) : Set Point :=
  {x | x ∈ range Base.place ∧ dist x 0 ≤ u}

lemma region_mono : Monotone region :=
  fun _ _ le _ h => ⟨h.1,h.2.trans le⟩

def On (x : Reel ι K D) (u : ℝ) : Prop :=
  ∀ i, (x i).On (region u)

/-- Bounded reach from zero in the base. -/
def Close (x : Reel ι K D) : Prop :=
  ∃ u : ℝ, On x u

variable {x y : Reel ι K D} {u : ℝ}

lemma On.mono (h : On x u) {v} (le : u ≤ v) : On x v :=
  fun _ => (h _).mono (region_mono le)

lemma On.pull (h : On x u) (f : E → D) : On (Reel.pull f x) u :=
  fun _ => (h _).pull _

lemma On.mul (h : On x u) (g : On y u) : On (x*y) u :=
  fun _ => (h _).mul (g _)

lemma On.prod {s : Finset κ} {x : κ → Reel ι K D}
    (h : ∀ k ∈ s, On (x k) u) : On (∏ k ∈ s, x k) u := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact fun _ => Factor.on_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma Close.pull (h : Close x) (f : E → D) : Close (Reel.pull f x) :=
  h.imp fun _ a => a.pull f

lemma Close.mul (h : Close x) (g : Close y) : Close (x*y) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  exact ⟨max u v,(h.mono (le_max_left ..)).mul (g.mono (le_max_right ..))⟩

lemma Close.cash (c) : Close (Reel.cash c : Reel ι K D) :=
  ⟨0, fun _ => Factor.on_cash _⟩

lemma Close.one : Close (1 : Reel ι K D) :=
  ⟨0, fun _ => Factor.on_one⟩

lemma Close.record (b : Base) (s : D → E) :
    Close (Reel.record (fun _ => b.place) s : Reel ι K D) :=
  ⟨dist b.place 0, fun _ => Factor.on_record (show b.place ∈ region _ from ⟨⟨_,rfl⟩,le_rfl⟩) _⟩

lemma Close.record_zero (s : D → E) :
    Close (Reel.record 0 s : Reel ι K D) := Close.record 0 s

lemma Close.prod {s : Finset κ} {x : κ → Reel ι K D}
    (h : ∀ k ∈ s, Close (x k)) : Close (∏ k ∈ s, x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

/-- Exact price after temperature limit; holds at every lens. -/
def Price [Finite D] (x : Reel Temp K D) (c : ℝ) : Prop :=
  ∀ ⦃ι⦄ (l : Lens ι K),
    l.Good (Reel.reindex l.t x) ∧ l.press (Reel.reindex l.t x) = c

namespace Price

variable [Finite D] [Finite E] {x : Reel Temp K D} {c : ℝ}

lemma relabel (h : Price x c) (e : E ≃ D) :
    Price (Reel.pull e x) c := by
  intro _ l
  simpa using h l

lemma shift (h : Price x c) (d : Temp → Base) :
    Price (Reel.shift d x) c := by
  intro _ l
  simpa using h l

lemma cash (h : Price x c) (d : ℝ) :
    Price (x * Reel.cash (fun _ => d)) (c+d) := by
  intro _ l
  rw [map_mul,Reel.reindex_cash]
  have t := (h l).1.cash (tendsto_const_nhds (x := d))
  exact ⟨t.good, by rw [← (h l).2, add_comm]; exact sub_eq_iff_eq_add.mp t.eq⟩

lemma prod (h : Price x c) {y : Reel Temp K E} {d}
    (g : Price y d) :
    Price (Reel.pull Prod.fst x * Reel.pull Prod.snd y) (c+d) := by
  intro _ l
  simpa [(h l).2,(g l).2] using (h l).1.prod (g l).1

lemma pi [Fintype ι] {x : ι → Reel Temp K D} {c : ι → ℝ}
    (h : ∀ i, Price (x i) (c i)) :
    Price (∏ i, Reel.pull (fun f : ι → D => f i) (x i)) (∑ i, c i) := by
  intro _ l
  simpa [fun i => (h i l).2] using Lens.good_pi _ fun i => (h i l).1

end Price

/-! Combining records -/

lemma record_mul (p : Point) (f : D → ι) (g : D → κ) :
    (Factor.record p f : Factor _ K _) * Factor.record p g =
      Factor.record p (fun a => (f a,g a)) := by
  let x : Factor Point K D := Factor.record p f
  let y : Factor Point K D := Factor.record p g
  let z : Factor Point K D := Factor.record p (fun a => (f a,g a))
  change x * y = z
  have hxy : x * y * z = x * y :=
    Factor.Holds.mul_record fun _ _ b => Prod.ext
      ((Factor.holds_record p f).mul y b)
      ((Factor.holds_record p g).dvd (dvd_mul_left y x) b)
  have hx : z * x = z :=
    Factor.Holds.mul_record fun _ _ b => congrArg Prod.fst (Factor.holds_record _ _ b)
  have hy : z * y = z :=
    Factor.Holds.mul_record fun _ _ b => congrArg Prod.snd (Factor.holds_record _ _ b)
  rw [← hxy, mul_comm, ← mul_assoc,hx,hy]

lemma record_pi [Fintype ι] (p : Point) :
    (∏ i, Factor.record p (fun f : ι → D => f i)) =
      (Factor.record p id : Factor _ K _) := by
  let z : Factor Point K (ι → D) := Factor.record p id
  let x (i : ι) := Factor.record (K:=K) p (fun f : ι → D => f i)
  have h : (∏ i, x i) * z = ∏ i, x i :=
    Factor.Holds.mul_record fun _ _ b => funext fun i =>
      (Factor.holds_record p (fun f : ι → D => f i)).dvd
        (Finset.dvd_prod_of_mem x (Finset.mem_univ i)) b
  have hx (i) : z * x i = z :=
    Factor.Holds.mul_record fun _ _ b => congrFun (Factor.holds_record p id b) i
  have hs (s : Finset ι) : z * ∏ i ∈ s, x i = z := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rwa [Finset.prod_insert hi, ← mul_assoc,hx]
  exact h.symm.trans ((mul_comm ..).trans (hs _))

/-- One-letter loop. Each reel is at a fixed ramp width, indexed by temperature. -/
@[ext] structure Loop (K D : Type) [NormedField K] where
  reel (R : ℕ+) : Reel Temp K D
  close (R) : Close (reel R)
  holds (R t) : (reel R t).Holds 0 id

namespace Loop

instance : Zero (Loop K D) :=
  ⟨⟨fun _ => Reel.record 0 id, fun _ => .record_zero _, fun _ _ => Factor.holds_record ..⟩⟩

@[simp] lemma reel_zero (R) : (0 : Loop K D).reel R = Reel.record 0 id := rfl

/-- Relabel (pulling back). -/
def pull (x : Loop K D) (e : E ≃ D) : Loop K E where
  reel R := Reel.pull e (x.reel R)
  close R := (x.close R).pull _
  holds R t := fun _ _ b => e.injective ((x.holds R t).pull e b)

@[simp] lemma reel_pull (x : Loop K D) (e : E ≃ D) (R) :
    (x.pull e).reel R = Reel.pull e (x.reel R) := rfl

@[simp] lemma pull_refl (x : Loop K D) : x.pull (.refl _) = x := by
  ext; simp

@[simp] lemma pull_pull (x : Loop K D) (e : E ≃ D) (f : ι ≃ E) :
    (x.pull e).pull f = x.pull (f.trans e) := by ext; simp; rfl

@[simp] lemma zero_pull (e : E ≃ D) : (0 : Loop K D).pull e = 0 := by
  ext R t
  exact Factor.record_congr _ fun _ _ => e.injective.eq_iff

def tensor (x : Loop K D) (y : Loop K E) : Loop K (D × E) where
  reel R := Reel.pull Prod.fst (x.reel R) * Reel.pull Prod.snd (y.reel R)
  close R := ((x.close R).pull _).mul ((y.close R).pull _)
  holds R t := fun _ _ b => Prod.ext
    (((x.holds R t).pull Prod.fst).mul _ b)
    (((y.holds R t).pull Prod.snd).dvd (dvd_mul_left ..) b)

@[simp] lemma reel_tensor (x : Loop K D) (y : Loop K E) (R) :
    (x.tensor y).reel R = Reel.pull Prod.fst (x.reel R) * Reel.pull Prod.snd (y.reel R) := rfl

@[simp] lemma tensor_zero_zero : (0 : Loop K D).tensor (0 : Loop K E) = 0 := by
  ext R t
  simp only [reel_tensor, reel_zero, Reel.pull_record, Pi.mul_apply, Reel.record_apply, id_eq]
  exact record_mul ..

section Pi

variable [Fintype ι]

def rawPi (x : ι → Loop K D) : Loop K (ι → D) where
  reel R := ∏ i, Reel.pull (fun f => f i) ((x i).reel R)
  close R := .prod fun i _ => ((x i).close R).pull _
  holds R t := by
    simp only [Finset.prod_apply, Reel.pull_apply]
    exact fun _ _ b => funext fun i =>
      (((x i).holds R t).pull (fun f : ι → D => f i)).dvd
        (Finset.dvd_prod_of_mem
          (fun j => Factor.pull (fun f : ι → D => f j) ((x j).reel R t))
          (Finset.mem_univ i)) b

/- Encapsulate to keep dependent uses cheap. -/
opaque piAux (x : ι → Loop K D) : {z : Loop K (ι → D) // z = rawPi x} :=
  ⟨_,rfl⟩

def pi (x : ι → Loop K D) := (piAux x).val

@[simp] lemma reel_pi (x : ι → Loop K D) (R) :
    (pi x).reel R = ∏ i, Reel.pull (fun f : ι → D => f i) ((x i).reel R) := by
  rw [pi,(piAux x).2]; rfl

@[simp] lemma pi_zero : pi (fun _ : ι => (0 : Loop K D)) = 0 := by
  ext R t
  simp [record_pi]

lemma on_reel_pi {x : ι → Loop K D} {u : ℝ} {R}
    (h : ∀ i, On ((x i).reel R) u) : On ((pi x).reel R) u := by
  rw [reel_pi]
  exact On.prod fun i _ => (h i).pull _

end Pi

/-- Contraction at separation H, right loop shifted to right. -/
def meet (x y : Loop K D) (R : ℕ+) (H : ℝ) : Reel Temp K D :=
  x.reel R * Reel.shift (fun _ => H • (east:Base)) (y.reel R)

lemma meet_pull (x y : Loop K D) (e : E ≃ D) (R H) :
    (x.pull e).meet (y.pull e) R H = Reel.pull e (x.meet y R H) := by
  simp [meet,Reel.pull_shift]

lemma meet_tensor (x y : Loop K D) (x' y' : Loop K E) (R H) :
    (x.tensor x').meet (y.tensor y') R H =
      Reel.pull Prod.fst (x.meet y R H) * Reel.pull Prod.snd (x'.meet y' R H) := by
  simp only [meet,reel_tensor,map_mul,Reel.pull_shift]
  exact mul_mul_mul_comm ..

lemma meet_pi [Fintype ι] (x y : ι → Loop K D) (R H) :
    (pi x).meet (pi y) R H =
      ∏ i, Reel.pull (fun f : ι → D => f i) ((x i).meet (y i) R H) := by
  simp [meet,Reel.pull_shift,Finset.prod_mul_distrib]

variable [Finite D] [Finite E]

def Earn (x y : Loop K D) (b : ℝ) : Prop :=
  ∃ e : ℕ+ → ℝ, Tendsto e atTop (𝓝 b) ∧ ∀ R, ∃ f : ℝ → ℝ,
    (∀ H > 0, Price (x.meet y R H) (f H)) ∧
    Tendsto (fun H => 4 * H * (f H - Real.log (Nat.card D) * H)) atTop (𝓝 (e R))

namespace Earn

variable {x y x' y' : Loop K D} {b : ℝ}

lemma of_price (h : Earn x y b)
    (g : ∀ R H, 0 < H → ∀s, Price (x.meet y R H) s → Price (x'.meet y' R H) s) :
    Earn x' y' b := by
  obtain ⟨e,l,Q⟩ := h
  refine ⟨e,l,fun R => ?_⟩
  obtain ⟨f,p,t⟩ := Q R
  exact ⟨f,fun H h => g _ H h _ (p _ h),t⟩

lemma pull (h : Earn x y b) (e : E ≃ D) : Earn (x.pull e) (y.pull e) b := by
  obtain ⟨c,l,Q⟩ := h
  refine ⟨c,l,fun R => ?_⟩
  obtain ⟨f,p,t⟩ := Q R
  rw [Nat.card_congr e]
  refine ⟨f,fun H h => ?_,t⟩
  rw [meet_pull]
  exact (p _ h).relabel e

lemma tensor [Nonempty D] [Nonempty E] {x' y' : Loop K E} {b'}
    (h : Earn x y b) (g : Earn x' y' b') : Earn (x.tensor x') (y.tensor y') (b+b') := by
  obtain ⟨c,l,Q⟩ := h
  obtain ⟨c',l',Q'⟩ := g
  refine ⟨_, l.add l', fun R => ?_⟩
  obtain ⟨f,p,t⟩ := Q R
  obtain ⟨f',p',t'⟩ := Q' R
  refine ⟨fun H => f H + f' H,fun H h => ?_,?_⟩
  · rw [meet_tensor]
    exact (p _ h).prod (p' _ h)
  · rw [Nat.card_prod, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact (t.add t').congr fun H => by dsimp only; ring

lemma copy (h : Earn x y b) (ι : Type) [Fintype ι] :
    Earn (pi (fun _ : ι => x)) (pi (fun _ => y)) (Nat.card ι * b) := by
  obtain ⟨c,l,Q⟩ := h
  refine ⟨_, l.const_mul _, fun R => ?_⟩
  obtain ⟨f,p,t⟩ := Q R
  refine ⟨fun H => Nat.card ι * f H,fun H h => ?_,?_⟩
  · rw [meet_pi]
    simpa [Nat.card_eq_fintype_card] using Price.pi (fun _ : ι => p _ h)
  · rw [Nat.card_fun,Nat.cast_pow,Real.log_pow]
    exact (t.const_mul _).congr fun H => by dsimp only; ring

lemma zero [Nonempty D] : Earn (0 : Loop K D) 0 0 := by
  refine ⟨_,tendsto_const_nhds,fun R => ⟨fun H => Real.log (Nat.card D) * H, ?_, by simp⟩⟩
  intro H h _ l
  dsimp only
  rw [meet, reel_zero, Reel.shift_record_zero, map_mul, Reel.reindex_record, Reel.reindex_record,
    mul_comm _ H]
  apply Lens.record_pair
  convert tendsto_const_nhds using 1
  ext
  have e : Isometry Base.place := Space.isometry_ofBase
  change dist (Base.place 0) (Base.place _) = _
  rw [e.dist_eq]
  simp [east.property,norm_smul,abs_of_pos h]

end Earn

/-- Eligibility to self-contract as a point. -/
structure Act (x : Loop K D) : Prop where
  self : Earn x x 0
  left : ∃ b, Earn x 0 b
  right : ∃ b, Earn 0 x b

namespace Act

variable {x : Loop K D} {y : Loop K E}

lemma zero [Nonempty D] : Act (0 : Loop K D) :=
  ⟨.zero, ⟨_,.zero⟩, ⟨_,.zero⟩⟩

lemma pull (h : Act x) (e : E ≃ D) : Act (x.pull e) :=
  ⟨h.self.pull _, h.left.imp fun _ a => by simpa using a.pull e,
    h.right.imp fun _ a => by simpa using a.pull e⟩

lemma tensor [Nonempty D] [Nonempty E] (h : Act x) (g : Act y) : Act (x.tensor y) where
  self := by simpa using h.self.tensor g.self
  left := by
    obtain ⟨_,a⟩ := h.left
    obtain ⟨_,b⟩ := g.left
    rw [← tensor_zero_zero]
    exact ⟨_, a.tensor b⟩
  right := by
    obtain ⟨_,a⟩ := h.right
    obtain ⟨_,b⟩ := g.right
    rw [← tensor_zero_zero]
    exact ⟨_, a.tensor b⟩

end Act
end Loop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
