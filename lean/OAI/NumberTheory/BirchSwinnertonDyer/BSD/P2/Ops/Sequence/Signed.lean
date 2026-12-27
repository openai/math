module

import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Bridges

/-!
# Signing the pencil intervals
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat

set_option backward.isDefEq.respectTransparency false

variable {C : Type} [SmallCategory C] [Abelian C] {X : C}

section Translation

open FM

variable {p : Palette X}
variable {G H : Type} [AddCommMonoid G] [Add H]
variable {b : G → H → Subobject X} {early : G → Prop}

lemma act_mul (f g : End X) (A : Subobject X) :
    A.push (f*g) = (A.push g).push f := Subobject.push_comp _ _ _

local instance unit_iso (r : (End X)ˣ) : IsIso (r : End X) :=
  (isUnit_iff_isIso _).mp r.isUnit

def enlarge {r : (End X)ˣ} (h : ↑r ∈ p.ops) : Palette X where
  ops := {g | ∃ f ∈ p.ops, ∃ n : ℕ, g = ↑((r ^ n)⁻¹) * f}
  together := by
    rintro _ ⟨f,hf,n,rfl⟩ _ ⟨g,hg,m,rfl⟩
    have cm (k : ℕ) {y} (hy : Commute (r : End X) y) : Commute ((r ^ k)⁻¹).val y :=
      (show Commute (↑(r ^ k)) y from hy.pow_left k).units_inv_left
    exact ((cm n ((cm m (Commute.refl _)).symm)).mul_right
      (cm n (p.together _ h _ hg))).mul_left
      ((cm m (p.together _ h _ hf)).symm.mul_right (p.together _ hf _ hg))


/-- Sign through translation by the context U. -/
lemma signed_plays (hb : p.Plays b early) (add : ∀ {a c}, early a → early c → early (a+c))
    (r : (End X)ˣ) (hr : ↑r ∈ p.ops) {U} (hU : early U)
    (act : ∀ {a}, early a → ∀ t, (b a t).push (r : End X) = b (a+U) t)
    (ok : G → Prop) (late : ∀ {a}, ok a → ∀ᶠ n : ℕ in atTop, early (a + n • U)) :
    ∃ d : G → H → Subobject X,
      (∀ {a} {n : ℕ}, early (a + n • U) → ∀ t,
        (d a t).push ((r ^ n).val) = b (a + n • U) t) ∧
      ∃ q : Palette X, q.Plays d ok := by
  classical
  have exists_block (a : G) (t : H) :
      ∃ A : Subobject X, ∀ n : ℕ, early (a + n • U) → A.push ((r ^ n).val) = b (a + n • U) t := by
    by_cases ha : ∃ n : ℕ, early (a + n • U)
    swap
    · exact ⟨⊥,fun _ h => (ha ⟨_,h⟩).elim⟩
    let k := Nat.find ha
    let A := (b (a + k • U) t).push ((r ^ k)⁻¹).val
    suffices h : ∀ n ≥ k, early (a + n • U) ∧ A.push ((r ^ n).val) = b (a + n • U) t from
      ⟨A, fun n hn => (h n (Nat.find_min' ha hn)).2⟩

    intro n hn
    induction n,hn using Nat.le_induction with
    | base =>
      refine ⟨Nat.find_spec ha, ?_⟩
      unfold A
      rw [← act_mul, Units.mul_inv, End.one_def, Subobject.push_id]
    | succ n _ ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ', Units.val_mul, act_mul, ih.2, act ih.1]
      exact ⟨add ih.1 hU,rfl⟩

  choose d hd using exists_block
  refine ⟨d, fun h t => hd _ t _ h, enlarge hr, ?_⟩
  intro J e k u hk a t ha test
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ j ∈ u, early (a j + n • U) :=
    ((eventually_all_finset u).mpr (fun j hj => late (ha j hj))).exists
  have test' : Test e k u (fun j => b (a j + n • U) (t j)) := by
    obtain ⟨x,hx,he,hk⟩ := test
    refine ⟨fun j => ap ((r ^ n).val) (x j), ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [← hd _ _ _ (hn j hj), mem_push]
      exact ⟨x j,hx j hj,rfl⟩
    · intro s t hst
      rw [← map_sum, ← map_sum, he _ _ hst]
    · exact (injective_ap _).ne hk |>.trans_eq (map_zero _)

  obtain ⟨g,he,hu,hg⟩ := hb e hk _ _ hn test'
  refine ⟨fun j => ↑((r ^ n)⁻¹) * g j, ?_, Units.isUnit _ |>.mul hu, ?_⟩
  · intro s t hst
    rw [← Finset.mul_sum, ← Finset.mul_sum, he _ _ hst]
  · intro j hj
    obtain ⟨gj,shift⟩ := hg j hj
    refine ⟨⟨_,gj,n,rfl⟩, ?_⟩
    intro c hc d
    obtain ⟨m,hm⟩ := (late hc).exists
    have early' := add (hn j hj) hm
    have eq : a j + c + (m+n) • U = (a j + n • U) + (c + m • U) := by
      rw [add_smul]; abel
    dsimp only
    have cm : Commute (r ^ m).val (g j) := (p.together _ hr _ gj).pow_left m
    rw [← Subobject.push_le_push_iff (r ^ (m+n)).val, hd _ _ _ (eq.symm ▸ early'),
      eq, ← act_mul, pow_add, Units.val_mul, ← mul_assoc, mul_assoc _ (r ^ n).val,
      Units.mul_inv, mul_one, cm.eq, act_mul, hd _ _ _ hm]
    exact shift _ hm _

end Translation

variable [LengthInf C] {I K : Type} [Fintype K] {P : K → Pencil}

section Scene

variable {G : Type} [AddCommMonoid G] [SemilatticeInf G]
variable (v : G → ℝ) (offset : (I → Bar K) → G)

@[expose] public section

/-- Laws to maintain through our successive extensions. -/
structure Scene (b : G → (I → Twist P) → Subobject X) (ok : G → Prop) : Prop where
  vol : ∀ {a}, ok a → ∀ t, esize (b a t) = ENNReal.ofReal (v a)
  mono : ∀ {a c}, ok a → ok c → a ≤ c → ∀ t, b a t ≤ b c t
  meet : ∀ {a c}, ok a → ok c → b (a ⊓ c) 0 = b a 0 ⊓ b c 0
  cue {x : Twist P} {m} {y : Fin m → Bar K × Twist P}
    (h : Cue x y) (i) {a} (ha : ok a) (t) : b a (t + solo i x) ≤
      Finset.univ.sup fun j => b (a + offset (solo i (y j).1)) (t + solo i (y j).2)

def wideVol [Fintype I] (a : I → Bar K) : ℝ := ∏ i, (a i).vol

def early (a : I → Bar K) : Prop := ∀ i, (a i).Early

abbrev always {G : Type} (_ : G) := True

end

variable {v offset} {b : G → (I → Twist P) → Subobject X} {ok : G → Prop}


public lemma Scene.diagonal (s : Scene v offset b ok) :
    Scene v offset (fun a t => ctrl X (fun _ => b a t)) ok where
  vol ha t := (ctrl_const _).trans (s.vol ha t)
  mono ha hc h t := ctrl_mono fun _ => s.mono ha hc h t
  meet ha hc := by rw [← ctrl_inf, s.meet ha hc]
  cue h i _ ha t := (ctrl_mono fun _ => s.cue h i ha t).trans_eq (ctrl_sup _ _)

/-- Unpadding by inclusion and length. -/
public lemma Scene.unpad (s : Scene v offset b ok)
    {a} (ha : ok a) (c : ℕ → G) (hc : ∀ n, ok (c n)) (hle : ∀ n, a ≤ c n)
    (ht : Tendsto (fun n => v (c n)) atTop (nhds (v a))) (t) :
    ctrl X (fun n => b (c n) t) = ctrl X (fun _ => b a t) :=
  (finite_unique (ctrl_mono fun n => s.mono ha (hc n) (hle n) t)
    ((ctrl_const _).trans (s.vol ha t))
    (ctrl_size _ ht (fun n => s.vol (hc n) t))).symm

end Scene

variable [Fintype I]


attribute [local instance] unit_iso

section Right

/-- Simultaneous shift on pencils. -/
def U : I → Bar K := fun _ => ((0,1),OrderDual.toDual 1)

section
omit [Fintype K] [Fintype I]

public lemma early_add {a c : I → Bar K} (ha : early a) (hc : early c) : early (a+c) :=
  fun i => (ha i).add (hc i)

lemma early_U : early (U : I → Bar K) :=
  fun _ _ => (zero_le_one : (0 : ℚ) ≤ 1)

lemma wide_U (a : I → Bar K) (i) : ((a+(U : I → Bar K)) i).wide = (a i).wide := by
  rw [Pi.add_apply, Bar.wide_add]
  simp [U,Bar.wide,Bar.left]

end

lemma late (a : I → Bar K) : ∀ᶠ n : ℕ in atTop, early (a + n • U) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (-(a i).left k)
  refine (eventually_ge_atTop n).mono fun m hm => ?_
  change (0 : ℚ) ≤ (a i).left k + m • (1 : ℚ)
  rw [nsmul_one, ← neg_le_iff_add_nonneg']
  exact hn.le.trans (by exact_mod_cast hm)

lemma vol_U (a : I → Bar K) : wideVol (a+U) = wideVol a := by
  simp only [wideVol,Bar.vol,wide_U]


lemma vol_nU (a : I → Bar K) (n : ℕ) : wideVol (a + n • U) = wideVol a := by
  induction n with
  | zero => simp
  | succ n ih => rwa [succ_nsmul, ← add_assoc, vol_U]

public def ε (n : ℕ) : ℚ := 1 / (n+1 : ℚ)

public lemma ε_pos (n) : 0 < ε n := by unfold ε; positivity

public lemma ε_zero : Tendsto (fun n => (ε n : ℝ)) atTop (nhds 0) := by
  simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Right padding with positive width. -/
def thin (n : ℕ) : I → Bar K :=
  fun _ => Bar.rent ((ε n : ℝ) • Pole.H) (fun _ => ε n)

omit [Fintype K] [Fintype I] in
lemma early_thin (n) : early (thin n : I → Bar K) :=
  fun _ => Bar.early_rent _ _

omit [Fintype K] [Fintype I] in
lemma thin_nonneg (n) : 0 ≤ (thin n : I → Bar K) := by
  have : 0 ≤ (ε n : ℝ) := by exact_mod_cast (ε_pos n).le
  exact fun _ => ⟨⟨smul_nonneg this Pole.H_nonneg, fun _ => (ε_pos n).le⟩, le_rfl⟩

lemma thin_volume (n) : 0 < wideVol (thin n : I → Bar K) := by
  refine Finset.prod_pos fun _ _ => Rectangle.vol_pos.mpr ?_
  rw [thin, Bar.wide_rent]
  simp [Rectangle.Positive, ε_pos]


lemma tends_thin (a : I → Bar K) :
    Tendsto (fun n => wideVol (a + thin n)) atTop (nhds (wideVol a)) := by
  have h (x : ℝ) : Tendsto (fun n => (x + ε n)⁺) atTop (nhds x⁺) := by
    simpa [posPart_def] using ((tendsto_const_nhds (x := x)).add ε_zero).max (tendsto_const_nhds (x := 0))
  refine tendsto_finsetProd _ fun i _ => ?_
  simp only [Bar.vol,Pi.add_apply,Bar.wide_add,thin,Bar.wide_rent]
  refine Tendsto.mul (tendsto_finsetProd _ fun k _ => ?_) ?_
  · simp only [Prod.snd_add, Pi.add_apply, Rat.cast_add]
    exact h _
  · simp
    exact h _

end Right

variable {p : Palette X} {b : (I → Bar K) → (I → Twist P) → Subobject X}

/-- A unit translating by U on diagonal initial blocks. -/
lemma ruler (s : Scene wideVol id b early) (hb : p.Plays b early) :
    ∃ r : (End ((diag C).obj X))ˣ, ↑r ∈ p.next.ops ∧
      ∀ {a}, early a → ∀ t, (ctrl X (fun _ => b a t)).push (r.val) =
        ctrl X (fun _ => b (a+U) t) := by
  have ok (n) : early (thin n + (U : I → Bar K)) :=
    early_add (early_thin _) early_U
  have nz (n) : b (thin n + U) 0 ≠ ⊥ := by
    intro h
    have e := s.vol (ok n) 0
    rw [h,esize_bot,vol_U] at e
    exact (ENNReal.ofReal_pos.mpr (thin_volume n)).ne e
  obtain ⟨f,hf,⟨r,rfl⟩,h⟩ := hb.one _ _ ok nz

  refine ⟨r,hf,fun {a} ha t => ?_⟩
  have hu := early_add ha early_U
  refine finite_unique (t := wideVol a) ?_ ?_ ?_
  · rw [← s.unpad hu (fun n => a + U + thin n)
      (fun _ => early_add hu (early_thin _))
      (fun _ => le_add_of_nonneg_right (thin_nonneg _)) (tends_thin _)]
    simpa only [zero_add, show ∀ n, thin n + U + a = a + U + thin n by intro; abel] using
      h (fun _ => a) (fun _ => ha) t
  · rw [esize_push_of_mono, ctrl_const, s.vol ha]
  · rw [ctrl_const,s.vol hu,vol_U]


/-- Signed extension. -/
lemma extend (s : Scene wideVol id b early) (hb : p.Plays b early)
    (r : (End X)ˣ) (hr : ↑r ∈ p.ops)
    (act : ∀ {a}, early a → ∀ t, (b a t).push (r : End X) = b (a+U) t) :
    ∃ d, Scene wideVol id d always ∧ (∃ q : Palette X, q.Plays d always) ∧
      ∀ {a}, early a → ∀ t, d a t = b a t := by
  obtain ⟨d,hd,plays⟩ := signed_plays hb early_add r hr early_U act always (fun _ => late _)
  refine ⟨d,?_,plays,?_⟩
  swap
  · intro a ha t
    simpa [End.one_def] using hd (a := a) (n := 0) (by simpa) t
  constructor

  · intro a _ t
    obtain ⟨n,ha⟩ := (late a).exists
    rw [← esize_push_of_mono (r ^ n).val, hd ha, s.vol ha, vol_nU]
  · intro a c _ _ h t
    obtain ⟨n,ha,hc⟩ := ((late a).and (late c)).exists
    rw [← Subobject.push_le_push_iff (r ^ n).val, hd ha, hd hc]
    exact s.mono ha hc (add_le_add h le_rfl) _
  · intro a c _ _
    obtain ⟨n,h,ha,hc⟩ := ((late (a ⊓ c)).and ((late a).and (late c))).exists
    apply Subobject.push_injective (r ^ n).val
    rw [hd h,Subobject.push_inf,hd ha,hd hc,inf_add,s.meet ha hc]
  · intro x m y h i a _ t
    obtain ⟨n,ha,hc⟩ := ((late a).and
      (eventually_all.mpr fun j => late (a + id (solo i (y j).1)))).exists
    rw [← Subobject.push_le_push_iff (r ^ n).val, hd ha, Subobject.push_finset_sup]
    refine (s.cue h i ha t).trans (Finset.sup_mono_fun fun j _ => ?_)
    rw [hd (hc j), add_right_comm]


/-- Extend from initial to signed rational contexts,
retaining laws and finite witnesses and agreeing on
the original blocks. -/
public theorem Scene.sign (s : Scene wideVol id b early) (hb : p.Plays b early) :
    ∃ d, Scene wideVol id d always ∧
      (∃ q : Palette ((diag C).obj X), q.Plays d always) ∧
      ∀ {a}, early a → ∀ t, d a t = ctrl X (fun _ => b a t) := by
  obtain ⟨r,hr,h⟩ := ruler s hb
  exact extend s.diagonal hb.diagonal r hr h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence
