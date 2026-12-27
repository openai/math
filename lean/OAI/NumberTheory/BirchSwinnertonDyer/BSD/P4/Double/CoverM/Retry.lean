module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Recurrence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

/-!
# Amplification by retrying on independent supports

Moving from sensors to joint lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

/-! ## Amplification: actions on the enlarged support -/

section
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    {T : BiAdd A B C} {G : B ⥤ C} {u : A} (g : T.left u ≅ G)

/-- Spectator-unit action. -/
def act (x : B) (a : u ⟶ u) : G.obj x ⟶ G.obj x :=
  g.inv.app x ≫ T.map a (𝟙 x) ≫ g.hom.app x

@[reassoc]
lemma act_nat {x y} (f : x ⟶ y) (a : u ⟶ u) :
    G.map f ≫ act g y a = act g x a ≫ G.map f := by
  simp only [act, Category.assoc, NatTrans.naturality_assoc, ← g.hom.naturality]
  simp [BiAdd.comp_map_assoc]

lemma act_id (x) : act g x (𝟙 u) = 𝟙 _ := by simp [act]

lemma act_comp (x) (a b) : act g x (a ≫ b) = act g x a ≫ act g x b := by
  simp [act, BiAdd.comp_map_assoc]

lemma act_sum (x) {ι : Type} [Fintype ι] (a : ι → (u ⟶ u)) :
    act g x (∑ i, a i) = ∑ i, act g x (a i) := by

  simp only [act, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  congr 2
  exact (T.right x).map_sum ..

private lemma act_via
    {D : Type*} [Category* D] [Preadditive D] {S : BiAdd D B C} {v : D}
    (f : S.left v ≅ G) (a b) {x y : B} (e : x ≅ y)
    (h : act g x a ≫ act f x b = act f x b ≫ act g x a) :
    act g y a ≫ act f y b = act f y b ≫ act g y a := by
  rw [← cancel_epi (G.map e.hom), act_nat_assoc, act_nat,
    ← Category.assoc, h, act_nat_assoc .., act_nat, Category.assoc]

end

universe h

private lemma act_reps
    {A B C : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    [HasVectors A] [HasVectors B] [HasVectors C]
    {T : BiAdd A B C} [Vec.Prod T] {G : B ⥤ C} [G.Additive] [Vec.Push G]
    (g : VecLeft T G) (x : B) (a : vunit A ⟶ vunit A) :
    act g.day.iso ((reps _).obj x) ((reps _).map a) = (reps _).map (act g.iso x a) := by
  have h : g.day.iso.hom.app ((reps _).obj x) = (reps _).map (g.iso.hom.app x) :=
    Category.id_comp _
  have k : g.day.iso.inv.app ((reps _).obj x) = (reps _).map (g.iso.inv.app x) :=
    Category.comp_id _
  have m := RepBy.map_day T a (𝟙 x)

  rw [(reps _).map_id] at m
  simp only [act, Functor.map_comp]
  exact congrArg₂ (· ≫ ·) k (congrArg₂ (· ≫ ·) m.symm h)

variable {A : Type*} [Ring A] {S S' T U : Subring A}
    (h : Cross S T U) (k : Cross S' T U)

abbrev unity :
    VecLeft h.kron.biAdd (RawOver.enlarge h.right) :=
  ⟨h.kron.biLUnit (RawOver.enlargeReindex h.right), h.kron.vec_lunit _⟩

private abbrev Coin (S : Subring A) := (vunit (RawOver S) ⟶ vunit (RawOver S))

private lemma act_enlarge (sub : S ≤ S') (x : RawOver T) (a : Coin S) :
    act (unity h).iso x a =
      act (unity k).iso x ((RawOver.enlarge sub).map a) := rfl

private lemma coin_commute {V : Subring A} (l : S ≤ V) (r : S' ≤ V)
    (c : ∀ x ∈ S, ∀ y ∈ S', Commute x y) (a : Coin S) (b : Coin S') :
    (RawOver.enlarge l).map a ≫ (RawOver.enlarge r).map b =
      (RawOver.enlarge r).map b ≫ (RawOver.enlarge l).map a := by
  refine (RawOver.forget V).map_injective ?_
  change (a.raw ≫ b.raw) = (b.raw ≫ a.raw)
  apply Proj.Hom.ext_matrix
  rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_comp]
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨⟩ -
  exact (c _ (a.raw_over _ _) _ (b.raw_over _ _)).eq.symm

private lemma raw_commute (c : ∀ x ∈ S, ∀ y ∈ S', Commute x y)
    (x : RawOver T) (a : Coin S) (b : Coin S') :
    act (unity h).iso x a ≫ act (unity k).iso x b =
      act (unity k).iso x b ≫ act (unity h).iso x a := by
  let V := U ⊓ Subring.centralizer (T : Set A)
  have l : S ≤ V := fun _ hz => ⟨h.left hz, fun _ ht => (h.commute _ hz _ ht).eq.symm⟩
  have r : S' ≤ V := fun _ hz => ⟨k.left hz, fun _ ht => (k.commute _ hz _ ht).eq.symm⟩
  have m : Cross V T U := ⟨inf_le_left, h.right, fun _ hx _ hy => (hx.2 _ hy).symm⟩
  rw [act_enlarge h m l, act_enlarge k m r, ← act_comp, ← act_comp]
  exact congrArg (act (unity m).iso x) (coin_commute l r c a b)

lemma act_commute (c : ∀ x ∈ S, ∀ y ∈ S', Commute x y)
    {x : Obj (RawOver T)} (hx : (reps _).essImage x) (a b) :
    act (unity h).day.iso x a ≫ act (unity k).day.iso x b =
      act (unity k).day.iso x b ≫ act (unity h).day.iso x a := by
  obtain ⟨X,⟨e⟩⟩ := hx
  apply act_via _ _ a b e
  obtain ⟨m,rfl⟩ := (reps (RawOver S)).map_surjective (X := vunit _) (Y := vunit _) a
  obtain ⟨n,rfl⟩ := (reps (RawOver S')).map_surjective (X := vunit _) (Y := vunit _) b
  rw [act_reps, act_reps]
  exact ((reps _).map_comp _ _).symm.trans
    ((congrArg _ (raw_commute h k c X m n)).trans ((reps _).map_comp _ _))

end

/-! ## Amplification: geometric error decay -/

section
open CategoryTheory.Preadditive
open scoped ENNReal

def miss (k : ℕ) : ℝ := 1 - (k : ℝ)⁻¹

lemma miss_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ miss k := by
  unfold miss
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hk))

lemma miss_lt_one {k : ℕ} (hk : 0 < k) : miss k < 1 := sub_lt_self _ (by positivity)

private lemma arithmetic {x y z : ℝ≥0∞} {k : ℕ} (hk : 0 < k) (hx : x ≠ ∞)
    (h : y + z ≤ x) (h' : x ≤ k * y) :
    z ≤ x * ENNReal.ofReal (miss k) := by
  obtain ⟨hy,hz⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hx h)
  have h₁ := ENNReal.toReal_mono hx h
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hy) h'
  rw [ENNReal.toReal_add hy hz] at h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h₂
  have h₃ : x.toReal * (k : ℝ)⁻¹ ≤ y.toReal := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [ENNReal.toReal_nonneg (a := y)]
  apply (ENNReal.toReal_le_toReal hz (ENNReal.mul_ne_top hx ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (miss_nonneg hk)]
  unfold miss
  linarith

variable {C : Type*} [Category* C] [Abelian C] (l : Len C ℝ≥0∞) {k : ℕ}

private lemma contract {W : C} (e p : W ⟶ W) (hk : 0 < k) (he : l.rk e ≠ ∞)
    (hp : p ≫ p = p) (hc : e ≫ p = p ≫ e)
    (a b : Fin k → (W ⟶ W)) (hs : ∑ j, a j ≫ p ≫ b j = 𝟙 _)
    (ha : ∀ j, e ≫ a j = a j ≫ e) :
    l.rk (e ≫ (𝟙 _ - p)) ≤ l.rk e * ENNReal.ofReal (miss k) := by
  refine arithmetic (y := l.rk (e ≫ p)) hk he ?_ ?_
  · rw [← l.size_inf_add_rk_comp e (𝟙 _ - p), ← l.size_imageSubobject]
    apply add_le_add_left
    apply l.size_mono
    refine le_inf ?_ ?_
    · rw [hc]; exact imageSubobject_comp_le ..
    · rw [Subobject.image_le_kernel_iff, Category.assoc, comp_sub, hp,
        Category.comp_id, sub_self, comp_zero]
  · conv_lhs => rw [← Category.comp_id e, ← hs, comp_sum]
    refine (l.rk_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _j : Fin k, l.rk (e ≫ p) := Finset.sum_le_sum fun j _ => by
        rw [← Category.assoc, ha, Category.assoc]
        refine (l.rk_comp_le_right ..).trans ?_
        rw [← Category.assoc]
        exact l.rk_comp_le_left ..
      _ = _ := by simp

variable {X W : C}

/-- Full projector on W, with a specified support of endomorphisms. -/
structure Thick (k : ℕ) (s : Set (W ⟶ W)) (p : W ⟶ W) : Prop where
  idem : p ≫ p = p
  mem : p ∈ s
  covers : ∃ a b : Fin k → (W ⟶ W), (∑ i, a i ≫ p ≫ b i) = 𝟙 _ ∧ ∀ i, a i ∈ s

lemma decay (s : ℕ → Set (W ⟶ W)) (p : ℕ → (W ⟶ W)) (E : ℕ → (X ⟶ W)) (n : ℕ)
    (cs : ∀ i j, i ≠ j → ∀ a ∈ s i, ∀ b ∈ s j, a ≫ b = b ≫ a)
    (hk : 0 < k) (hp : ∀ i, Thick k (s i) (p i))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hl : l W ≤ ENNReal.ofReal M)
    (step : ∀ i, i < n → ∃ a : X ⟶ X,
      l.rk (E (i+1) - a ≫ E i ≫ (𝟙 _ - p i)) ≤ ENNReal.ofReal ε) :
    l.rk (E n) ≤ ENNReal.ofReal (M * miss k ^ n + n * ε) := by
  let r i := 𝟙 _ - p i
  let e : ℕ → (W ⟶ W) := Nat.rec (𝟙 _) (fun i f => f ≫ r i)
  have hz : e 0 = 𝟙 _ := rfl
  have he i : e (i+1) = e i ≫ r i := rfl
  have cm j a (ha : a ∈ s j) i (h : i ≤ j) : e i ≫ a = a ≫ e i := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      have t : r i ≫ a = a ≫ r i := by
        rw [show r i = 𝟙 _ - p i from rfl,
          sub_comp, comp_sub, Category.id_comp, Category.comp_id,
          cs i j (by omega) _ (hp i).mem _ ha]
      rw [he, Category.assoc, t, ← Category.assoc, ih (by omega), Category.assoc]
  have ge i : l.rk (e i) ≤ ENNReal.ofReal (M * miss k ^ i) := by
    induction i with
    | zero => simpa [hz]
    | succ i ih =>
      rw [he, pow_succ, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hM (pow_nonneg (miss_nonneg hk) _))]
      obtain ⟨a,b,ab,ha⟩ := (hp i).covers
      exact (contract l _ _ hk (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ih)
        (hp i).idem (cm _ _ (hp i).mem i le_rfl) a b ab
        (fun j => cm _ _ (ha j) i le_rfl)).trans (mul_le_mul_left ih _)
  have approx i (h : i ≤ n) :
      ∃ g, l.rk (E i - g ≫ e i) ≤ ENNReal.ofReal (i * ε) := by
    induction i with
    | zero => exact ⟨E 0, by simp [hz]⟩
    | succ i ih =>
      obtain ⟨a,ha⟩ := step i h
      obtain ⟨g,hg⟩ := ih (by omega)
      refine ⟨a ≫ g, ?_⟩
      let δ := a ≫ (E i - g ≫ e i) ≫ r i
      have w : E (i+1) - (a ≫ g) ≫ e (i+1) =
          δ + (E (i+1) - a ≫ E i ≫ r i) := by
        simp only [δ, he, sub_comp, comp_sub, Category.assoc]
        abel
      rw [w, Nat.cast_succ, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hε]
      refine (l.rk_add_le ..).trans (add_le_add ?_ ha)
      exact (l.rk_comp_le_right ..).trans ((l.rk_comp_le_left ..).trans hg)
  obtain ⟨g,hg⟩ := approx n le_rfl
  rw [ENNReal.ofReal_add (mul_nonneg hM (pow_nonneg (miss_nonneg hk) _)) (by positivity),
    ← add_sub_cancel (g ≫ e n) (E n)]
  exact (l.rk_add_le ..).trans (add_le_add ((l.rk_comp_le_right ..).trans (ge n)) hg)

end

/-! ## Winning and losing lanes -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {Z : α → AxBlock ℝ J} {U : α → AxBlock ℝ K}

namespace Query

variable (q : Query R v B) (h : ∀ i, Forked (Z i).s (B i).s (U i).s)

@[instance_reducible]
def down : Lane (q.grow (fun i => (h i).right)) (q.tensor h (Token.unit ..)) where
  i := (Seen.lunit h).inv.app q.A.obj
  x := (Seen.lunit h).inv.app q.X.obj
  y := (Seen.lunit h).hom.app q.Y.obj
  j := (Seen.lunit h).hom.app q.D.obj
  left := (Seen.lunit h).inv.naturality q.a
  right := ((Seen.lunit h).hom.naturality q.b).symm
  lx := (Rig.lIso_lunit h q.X.represented).inv
  ly := (Rig.lIso_lunit h q.Y.represented).hom

@[instance_reducible]
def up : Lane (q.tensor h (Token.unit ..)) (q.grow (fun i => (h i).right)) where
  i := (Seen.lunit h).hom.app q.A.obj
  x := (Seen.lunit h).hom.app q.X.obj
  y := (Seen.lunit h).inv.app q.Y.obj
  j := (Seen.lunit h).inv.app q.D.obj
  left := (Seen.lunit h).hom.naturality q.a
  right := ((Seen.lunit h).inv.naturality q.b).symm
  lx := (Rig.lIso_lunit h q.X.represented).hom
  ly := (Rig.lIso_lunit h q.Y.represented).inv

private lemma conj {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y} (f : X ⟶ Y) :
    e.inv.app X ≫ F.map f ≫ e.hom.app Y = G.map f := by
  rw [e.hom.naturality]
  simp

lemma mass_down : (q.down h).mass = (q.grow (fun i => (h i).right)).d := conj (Seen.lunit h) q.d
lemma mass_up : (q.up h).mass = (q.tensor h (Token.unit ..)).d := conj (Seen.lunit h).symm q.d

end Query

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    {T : BiAdd C D E} {G : D ⥤ E} {u : C} (g : T.left u ≅ G)

open CategoryTheory.Preadditive

private lemma thick_act {H : C} (x : D) (d : Retract H u)
    {k : ℕ} (e : (⨁ fun _ : Fin k => H) ≅ u) :
    Thick k (Set.range (act g x)) (act g x (d.r ≫ d.i)) := by
  let a (j : Fin k) := e.inv ≫ biproduct.π _ j ≫ d.i
  let b (j : Fin k) := d.r ≫ biproduct.ι (fun _ => H) j ≫ e.hom
  have h : ∑ j, a j ≫ (d.r ≫ d.i) ≫ b j = 𝟙 _ := by
    simp only [a,b, Category.assoc, d.retract_assoc, ← comp_sum]
    conv_lhs =>
      arg 2
      arg 2
      ext
      rw [← Category.assoc]
    rw [← sum_comp, biproduct.total, Category.id_comp, e.inv_hom_id]

  refine ⟨?_, ⟨_,rfl⟩, fun j => act g x (a j), fun j => act g x (b j), ?_, fun j => ⟨_,rfl⟩⟩
  · rw [← act_comp, Category.assoc, d.retract_assoc]
  · simp only [← act_comp, ← act_sum, h, act_id]

private lemma thick_miss {H : C} (x : D) (d : Retract H u)
    {k : ℕ} (e : (⨁ fun _ : Fin k => H) ≅ u) :
    Thick k (Set.range (act g x)) (𝟙 _ - act g x (𝟙 _ - d.r ≫ d.i)) := by
  have h (a : u ⟶ u) : act g x (𝟙 _ - a) = 𝟙 _ - act g x a := by
    rw [← act_id g x]
    have h : T.map (𝟙 _ - a) (𝟙 x) = T.map (𝟙 u) (𝟙 x) - T.map a (𝟙 x) :=
      (T.right x).map_sub ..
    simp only [act,h,comp_sub,sub_comp]
  rw [h, sub_sub_cancel]
  exact thick_act g x d e

end

namespace Query

open CategoryTheory.Preadditive

variable (q : Query R v B) (h : ∀ i, Forked (Z i).s (B i).s (U i).s)
    {H : Token R v Z} {k : ℕ}

def masks (s : Sonde R v U) :
    Set ((q.grow (fun i => (h i).right)).D.obj s ⟶
      (q.grow (fun i => (h i).right)).D.obj s) :=
  Set.range (act (s.lunit h).day.iso (q.D.obj (s.withBlock B)))

private lemma mask (m : Seen.unit R v Z ⟶ Seen.unit R v Z)
    (hl : (Token.unit R v Z).rig.Lift (Token.unit R v Z).rig m)
    (s : Sonde R v U) :
    ((q.up h).j ≫ (q.path h hl hl).j ≫ (q.down h).j) s =
      act (s.lunit h).day.iso (q.D.obj (s.withBlock B)) (m (s.withBlock Z)) := rfl

lemma lanes (w : H.Win k) :
    let p := q.grow (fun i => (h i).right)
    ∃ c : p.Lane (q.tensor h H), ∃ d : p.Lane p,
      c.mass + d.mass = p.d ∧
      ∀ s, Thick k (q.masks h s) (𝟙 (p.D.obj s) - d.j s) := by
  obtain ⟨i,hi,r,hr,e⟩ := w.retract
  let u := Token.unit R v Z
  let m : Seen.unit R v Z ⟶ Seen.unit R v Z := 𝟙 _ - r ≫ i
  have hu : u.rig.Lift u.rig m := u.rig.lift_id.sub (hr.comp hi)
  have split : r ≫ i + m ≫ m = 𝟙 _ := by
    dsimp only [m]
    rw [sub_comp, Category.id_comp, comp_sub, Category.comp_id,
      Category.assoc, ← Category.assoc i, e, Category.id_comp, sub_self, sub_zero,
      add_sub_cancel]
  let win := q.path h (H := u) (S := H) hr hi
  let lose := q.path h hu hu
  have t : win.mass + lose.mass = (q.tensor h u).d := by
    rw [path_mass, path_mass, ← BiAdd.map_add₁, split]
    rfl
  have k' : (lose.trans (q.up h)).mass = lose.mass := by rw [Lane.mass_trans, mass_up]
  let miss := (q.down h).trans (lose.trans (q.up h))
  have f : miss.j = (q.up h).j ≫ lose.j ≫ (q.down h).j := Category.assoc ..
  refine ⟨(q.down h).trans win, miss, ?_, fun s => ?_⟩
  · dsimp only [miss]
    rw [Lane.mass_trans, Lane.mass_trans, k', ← comp_add, ← add_comp, t]
    exact mass_down q h
  · let z := s.withBlock Z
    rw [f, mask]
    exact without_expected_type thick_miss (T := (s.tensor h).day)
      (G := Obj.change (s.grow v id (fun i => (h i).right))) (u := vunit _)
      (H := H.obj z) (s.lunit h).day.iso (q.D.obj (s.withBlock B))
      ⟨i z, r z, congrFun e z⟩ (w.copies z).some

end Query

end

/-! ## Independent amplification -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {U : α → AxBlock ℝ K}

namespace Query

variable (q : Query R v B)

private lemma step
    {p : Query R (v.comp start) (fun i => B (start i))}
    (a : (q.re start).Lane p) (d : (q.re start).Lane (q.re start))
    (h : a.mass + d.mass = (q.re start).d)
    (g : p.Var) (f : (q.re start).Var)
    (s : Sonde R v B) (i : ℕ)
    (recurrence : f (spot s (i+1)) = (a.send g + d.send f) (spot s i)) :
    let E : ℕ → ((q.re start).A.obj (spot s i) ⟶ (q.re start).D.obj (spot s i)) :=
      fun j => (q.re start).res f (spot s j)
    let proj := 𝟙 _ - d.j (spot s i)
    s.sense.len.rk (E (i+1) - d.i (spot s i) ≫ E i ≫ (𝟙 _ - proj)) ≤
      s.sense.len.rk (p.res g (spot s i)) := by
  intro E proj
  have e : E (i+1) = (q.re start).res (a.send g + d.send f) (spot s i) :=
    congrArg (fun x => q.d s - q.a s ≫ x ≫ q.b s) recurrence
  rw [show 𝟙 _ - proj = d.j (spot s i) from sub_sub_cancel ..,
    e, a.bills d h]
  have k := a.toll g (spot s i)
  apply Eq.trans_le _ k
  exact congrArg s.sense.len.rk (add_sub_cancel_right ((a.i ≫ p.res g ≫ a.j) (spot s i))
    ((d.i ≫ (q.re start).res f ≫ d.j) (spot s i)))

private lemma finish (f : (q.re start).Var)
    (l : (q.re start).X.rig.Lift (q.re start).Y.rig f)
    {ε : α → ℝ} (n : α → ℕ)
    (r : ∀ s : Sonde R v B,
      s.sense.len.rk ((q.re start).res f (spot s (n s.i))) ≤ ENNReal.ofReal (ε s.i)) :
    q.Approx ε := by
  let j : α → Tries α := fun i => ⟨i,n i⟩
  have e : (q.re start).re j = q :=
    (q.pull_comp start (.refl _) j (.refl _) (.refl _)).trans q.pull_id
  rw [← e]
  exact ⟨_,l.pull j (.refl _),r⟩

private lemma repeat_lanes {k : ℕ}
    {p : Query R (v.comp start) (fun i => B (start i))}
    (a : (q.re start).Lane p) (d : (q.re start).Lane (q.re start))
    (h : a.mass + d.mass = (q.re start).d)
    (m : ∀ s : Sonde R v B, ℕ → Set (q.D.obj s ⟶ q.D.obj s))
    (thick : ∀ s i, Thick k (m s i) (𝟙 _ - d.j (spot s i)))
    (cross : ∀ s i j, i ≠ j → ∀ x ∈ m s i, ∀ y ∈ m s j, x ≫ y = y ≫ x)
    (pos : 0 < k)
    {ε M : α → ℝ} (lo : ∀ i, 0 ≤ ε i) (nonneg : ∀ i, 0 ≤ M i)
    (ok : p.Approx (ε ∘ start))
    (hl : ∀ s : Sonde R v B, s.sense.len (q.D.obj s) ≤ ENNReal.ofReal (M s.i))
    (n : α → ℕ) (cheap : Bound.Poly v.v (fun i => n i)) :
    q.Approx (fun i => M i * miss k ^ n i + n i * ε i) := by
  obtain ⟨g,l,u⟩ := ok
  obtain ⟨f,r,hf⟩ := Arbor.climb n cheap q.X q.Y (a.lift l) d.lx d.ly
  refine finish q f r n fun s => decay (X := q.A.obj s) s.sense.len (m s)
    (fun i => 𝟙 _ - d.j (spot s i)) (fun j => (q.re start).res f (spot s j)) (n s.i)
    (cross s) pos (thick s) (nonneg _) (lo _) (hl s) fun i hi => ?_
  exact ⟨_,(step q a d h g f s i (hf s i hi)).trans (u (spot s i))⟩

variable {Z : Tries α → AxBlock ℝ J}
    (sub : ∀ i, (B i).s ⊆ (U i).s)
    (h : ∀ i, Forked (Z i).s (B (start i)).s (U (start i)).s)

private abbrev fam (s : Sonde R v U) (j : ℕ) :
    Set ((q.grow sub).D.obj s ⟶ (q.grow sub).D.obj s) :=
  (q.re start).masks h (spot s j)

private lemma independent
    (disj : ∀ i, Pairwise fun j l => Disjoint (Z ⟨i,j⟩).s (Z ⟨i,l⟩).s)
    (s : Sonde R v U) (j l : ℕ) (hn : j ≠ l) :
    ∀ x ∈ q.fam sub h s j, ∀ y ∈ q.fam sub h s l, x ≫ y = y ≫ x := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  let M := (R.refine s.p).palettePlus s.n
  let t j := M.cross ((spot s j).forked h)
  exact act_commute (t j) (t l)
    (M.commute (Set.disjoint_image_of_injective phy.injective (disj s.i hn)))
    (q.D.represented.sense (s.withBlock B)) a b

private lemma adapt {H : Token R (v.comp start) Z} {k : ℕ} (win : H.Win k) :
    let p := (q.grow sub).re start
    ∃ c : p.Lane ((q.re start).tensor h H), ∃ d : p.Lane p,
      c.mass + d.mass = p.d ∧
      ∀ s i, Thick k (q.fam sub h s i) (𝟙 (p.D.obj (spot s i)) - d.j (spot s i)) := by
  intro p
  obtain ⟨c,d,m,t⟩ := (q.re start).lanes h win
  have iso (x : Token R v B) :
      ((x.re start).grow (U := fun i => U (start i)) (fun i => sub (start i))).rig.LIso
        ((x.grow sub).re start).rig (.refl _) :=
    (Rig.lIso_grow_pull id .rfl sub start .rfl .rfl .rfl x.represented).symm
  exact ⟨
    ⟨c.i,c.x,c.y,c.j,c.left,c.right,
      c.lx.replace (iso q.X) (Rig.lIso_refl _), c.ly.replace (Rig.lIso_refl _) (iso q.Y)⟩,
    ⟨d.i,d.x,d.y,d.j,d.left,d.right,
      d.lx.replace (iso q.X) (iso q.X), d.ly.replace (iso q.Y) (iso q.Y)⟩,
    m, fun s i => t (spot s i)⟩

/-- Amplification with independent retries on disjoint spare blocks. -/
lemma retry
    (disj : ∀ i, Pairwise fun j l => Disjoint (Z ⟨i,j⟩).s (Z ⟨i,l⟩).s)
    {H : Token R (v.comp start) Z} {k : ℕ} (pos : 0 < k) (win : H.Win k)
    {ε M : α → ℝ} (lo : ∀ i, 0 ≤ ε i) (nonneg : ∀ i, 0 ≤ M i)
    (hl : ∀ s : Sonde R v B, s.sense.len (q.D.obj s) ≤ ENNReal.ofReal (M s.i))
    (n : α → ℕ) (cheap : Bound.Poly v.v (fun i => n i))
    (ok : ((q.re start).tensor h H).Approx (ε ∘ start)) :
    (q.grow sub).Approx (fun i => M i * miss k ^ n i + n i * ε i) := by
  obtain ⟨c,d,m,t⟩ := q.adapt sub h win
  refine (q.grow sub).repeat_lanes c d m (q.fam sub h) t
    (q.independent sub h disj) pos lo nonneg ok ?_ n cheap
  exact fun s => (s.len_grow sub _).trans_le (hl (s.withBlock B))

end Query

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
