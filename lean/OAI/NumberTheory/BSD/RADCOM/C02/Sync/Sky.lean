module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sound

/-!
# Web of directions at infinity
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology


lemma dist_transport {X Y : Type*} [Cat X] [Cat Y] {x y : Tits X} {z w : Tits Y}
    (h : ∀ t, dist (x t) (y t) = dist (z t) (w t)) : dist x y = dist z w :=
  tendsto_nhds_unique_of_eventuallyEq (x.tends y) (z.tends w)
    (.of_forall fun t => by simp only [h t])

variable {F : Frame} {A B : F} {W : Web F} [Lat W]

/-- Web of directions at infinity. -/
@[instance_reducible]
def sky (W : Web F) [Lat W] : Web F where
  Pt A := Tits (W A)
  act g x := ⟨_, ray_act g x.isRay, fun _ h => by rw [x.nonpos h, Web.act_zero]⟩
  ten x y := ⟨_, ray_ten x.isRay y.isRay, fun _ h => by rw [x.nonpos h, y.nonpos h, Web.ten_zero]⟩
  act_id x := Tits.ext <| funext fun t => W.act_id (x t)
  act_seq g h x := Tits.ext <| funext fun t => W.act_seq g h (x t)
  act_par g h x y := Tits.ext <| funext fun t => W.act_par g h (x t) (y t)
  act_swap x y := Tits.ext <| funext fun t => W.act_swap (x t) (y t)
  act_assoc x y z := Tits.ext <| funext fun t => W.act_assoc (x t) (y t) (z t)
  act_unitor x := Tits.ext <| funext fun t => W.act_unitor (x t)
  act_zero g := Tits.ext <| funext fun _ => W.act_zero g
  ten_zero A B := Tits.ext <| funext fun _ => W.ten_zero A B
  dist_act g x y := dist_transport fun t => W.dist_act g (x t) (y t)
  dist_ten_r x y z := dist_transport fun t => W.dist_ten_r (x t) (y t) (z t)

def atTime (t : ℝ) (x : sky W A) : W A := Tits.path x t

lemma sky_ext {x y : sky W A} (h : ∀ t, atTime t x = atTime t y) : x = y :=
  Tits.ext <| funext h

lemma atTime_zero (t : ℝ) : atTime t (0 : sky W A) = 0 := rfl
lemma atTime_act (t : ℝ) (g : A ⟶ᵍ B) (x : sky W A) :
    atTime t (g ▷ᵍ x) = g ▷ᵍ atTime t x := rfl
lemma atTime_ten (t : ℝ) (x : sky W A) (y : sky W B) :
    atTime t (x ⊗ᵍ y) = atTime t x ⊗ᵍ atTime t y := rfl

instance : LatData (sky W) where
  comparison A := inferInstanceAs (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Tits (W A)))
  complete A := inferInstanceAs (CompleteSpace (Tits (W A)))
  kit A := LatKit.of (Tits (W A))

lemma atTime_shift (t : ℝ) (x : sky W A) (s : ℝ) :
    atTime t (shift x s) = shift (atTime t x) (max t 0 * s) := Tits.shift_formula ..

abbrev Sees (x : ℝ → W A) (p : sky W A) := Heads x p
lemma seen (p : sky W A) : Sees (fun t => atTime t p) p := Tits.heads p


namespace Sees

variable {x y : ℝ → W A} {p q : sky W A}

lemma eq (hx : Sees x p) (hy : Sees y q) (h : ∀ t, x t = y t) : p = q :=
  Heads.unique hx (funext h ▸ hy)

lemma inf (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊓ y t) (p ⊓ q) := Heads.inf hx hy
lemma sup (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊔ y t) (p ⊔ q) := Heads.sup hx hy

lemma act (hx : Sees x p) (g : A ⟶ᵍ B) :
    Sees (fun t => g ▷ᵍ x t) (g ▷ᵍ p) := by
  change Tendsto (fun t => dist _ (atTime t _) / _) _ _
  simp only [atTime_act, Web.dist_act]
  exact hx

lemma ten {y : ℝ → W B} {q : sky W B} (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊗ᵍ y t) (p ⊗ᵍ q) :=
  Heads.map₂ (f := fun x y => x ⊗ᵍ y) (fun _ _ _ _ => Web.dist_ten_le ..)
    hx hy (seen (p ⊗ᵍ q))

end Sees


instance : Lat (sky W) where
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := (((seen x).inf (seen y)).act g).eq
    (((seen x).act g).inf ((seen y).act g)) (fun _ => Lat.act_inf ..)
  act_shift g x s := sky_ext fun t => by
    rw [atTime_act, atTime_shift, atTime_shift, atTime_act, Lat.act_shift]
  inf_ten x y z := (((seen x).inf (seen y)).ten (seen z)).eq
    (((seen x).ten (seen z)).inf ((seen y).ten (seen z))) (fun _ => Lat.inf_ten ..)
  sup_ten x y z := (((seen x).sup (seen y)).ten (seen z)).eq
    (((seen x).ten (seen z)).sup ((seen y).ten (seen z))) (fun _ => Lat.sup_ten ..)
  shift_ten x s y := sky_ext fun t => by
    rw [atTime_ten, atTime_shift, atTime_shift, atTime_ten, Lat.shift_ten]

instance : Conic (sky W) where
  cone A := ConeKit.of (Tits (W A))

lemma sky_solar : AxialSolar (atTime 1 : sky W A → W A) := Tits.axialSolar_evalOne

lemma sky_size (x : sky W A) : size x = size (atTime 1 x) := Tits.size_eq x
lemma sky_len (x : sky W A) : len x = len (atTime 1 x) := Tits.len_eq x
lemma sky_center (x : sky W A) : Center x ↔ Center (atTime 1 x) := by
  unfold Center
  rw [sky_size, atTime_ten, sky_size x]

lemma sky_trivial (h : TrivialCenter W) : TrivialCenter (sky W) where
  center x hx := (sky_center x).mpr (h.center _ ((sky_len x).symm.trans hx))

lemma atTime_dil {s : ℝ} (hs : 0 ≤ s) (x : sky W A) (t : ℝ) :
    atTime t (dil s x) = atTime (s*t) x := Tits.dil_apply hs x t

variable [Copies F] [Blocks W]

instance : BlockData (sky W) where
  stack I {_} x := ⟨_, ray_stack I _ (fun i => Tits.isRay (x i)), fun _ h => by
    simp only [Tits.nonpos (x _) h, stack_zero]⟩
  mix I {_} g x := ⟨_, ray_mix I g (Tits.isRay x), fun _ h => by rw [Tits.nonpos x h, mix_zero]⟩

lemma atTime_stack (t : ℝ) (I : Slots) (x : I → sky W A) :
    atTime t (stack I x) = stack I (fun i => atTime t (x i)) := rfl
lemma atTime_mix (t : ℝ) (I : Slots) (g : I.GLQ) (x : sky W (F.copy I ▣ A)) :
    atTime t (mix I g x) = mix I g (atTime t x) := rfl

lemma Sees.mix (I : Slots) (g : I.GLQ) {x : ℝ → W (F.copy I ▣ A)}
    {p : sky W (F.copy I ▣ A)} (hx : Sees x p) :
    Sees (fun t => G.mix I g (x t)) (G.mix I g p) := by
  change Tendsto (fun t => dist _ (atTime t _) / _) _ _
  simp only [atTime_mix, Blocks.dist_mix]
  exact hx


lemma sees_stack (I : Slots) {x : I → ℝ → W A} {p : I → sky W A}
    (hx : ∀ i, Sees (x i) (p i)) :
    Sees (fun t => stack I (fun i => x i t)) (stack I p) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (div_nonneg dist_nonneg ht.le)
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_all.mpr
      (fun i => (tendsto_order.mp (hx i)).2 (a/2) (by linarith))] with t ht h
    exact lt_of_le_of_lt ((div_le_iff₀ ht).mpr
      (dist_stack_le I fun i => (div_le_iff₀ ht).mp (h i).le)) (by linarith)

omit [Copies F] [Blocks W] in
lemma atTime_only (t : ℝ) (I : Slots) (i : I) (x u : sky W A) (j : I) :
    atTime t (I.only i x u j) = I.only i (atTime t x) (atTime t u) j := by
  unfold Slots.only
  split <;> rfl


lemma Sees.pairStack {x y : ℝ → W A} {p q : sky W A}
    (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊕ᵍ y t) (p ⊕ᵍ q) := by
  unfold G.pairStack
  exact sees_stack .two (x := fun i t => match i with | false => x t | true => y t)
    (fun | false => hx | true => hy)

omit [Copies F] [Blocks W] in
lemma atTime_mono {x y : sky W A} (h : x ≤ y) (t : ℝ) :
    atTime t x ≤ atTime t y := h t

instance : Blocks (sky W) where
  stack_inf I {_} x y := (sees_stack I (fun i => (seen (x i)).inf (seen (y i)))).eq
    ((sees_stack I fun i => seen (x i)).inf (sees_stack I fun i => seen (y i)))
    (fun _ => Blocks.stack_inf ..)
  stack_sup I {_} x y := (sees_stack I (fun i => (seen (x i)).sup (seen (y i)))).eq
    ((sees_stack I fun i => seen (x i)).sup (sees_stack I fun i => seen (y i)))
    (fun _ => Blocks.stack_sup ..)
  stack_shift I {_} x s := sky_ext fun t => by
    simp only [atTime_stack, atTime_shift, Blocks.stack_shift]
  dist_stack I {_} x y := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((seen (stack I x)).dist (seen (stack I y))).pow 2)
      ((tendsto_finsetSum _ (fun i _ => ((seen (x i)).dist (seen (y i))).pow 2)).div_const _)
      (.of_forall fun t => ?_)
    simp only [div_pow, atTime_stack, Blocks.dist_stack, ← Finset.sum_div]
    rw [div_right_comm]
  stack_const I {_} x := sky_ext fun t => Blocks.stack_const I (atTime t x)
  stack_ten I {_ _} x y := sky_ext fun t =>
    Blocks.stack_ten I (fun i => atTime t (x i)) (atTime t y)
  ctrl_stack I {_ _} g x := sky_ext fun t =>
    Blocks.ctrl_stack I g (fun i => atTime t (x i))
  perm_stack I J {_} e x := sky_ext fun t =>
    Blocks.perm_stack I J e (fun i => atTime t (x i))
  fuse_stack I J {_} x := sky_ext fun t =>
    Blocks.fuse_stack I J (fun i j => atTime t (x i j))
  mix_id I {_} x := sky_ext fun t => Blocks.mix_id I (atTime t x)
  mix_trans I {_} g h x := sky_ext fun t => Blocks.mix_trans I g h (atTime t x)
  mix_inf I {_} g x y := (((seen x).inf (seen y)).mix I g).eq
    (((seen x).mix I g).inf ((seen y).mix I g)) (fun _ => Blocks.mix_inf ..)
  mix_shift I {_} g x s := sky_ext fun t => by
    simp only [atTime_mix, atTime_shift, Blocks.mix_shift]
  dist_mix I {_} g x y := dist_transport fun t =>
    Blocks.dist_mix I g (atTime t x) (atTime t y)
  mix_act I {_ _} g e x := sky_ext fun t => Blocks.mix_act I g e (atTime t x)
  mix_ten I {_ _} g x y := sky_ext fun t => Blocks.mix_ten I g (atTime t x) (atTime t y)
  mix_const I {_} g x := sky_ext fun t => Blocks.mix_const I g (atTime t x)
  mix_only I {_} g i j hg x u h := sky_ext fun t => by
    simp only [atTime_mix, atTime_stack, atTime_only]
    exact Blocks.mix_only I g i j hg _ _ (atTime_mono h t)
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have l := ((seen x).pairStack (seen y)).mix .two Slots.boolShear
    have r := (seen v).pairStack (seen u)
    have e (t) := Blocks.shear_elim _ _ _ _ (atTime_mono h₁ t) (atTime_mono h₂ t)
      (atTime_mono h₃ t) (atTime_mono h₄ t)
    exact ⟨(l.inf r).eq (((seen x).inf (seen y)).pairStack (seen u)) (fun t => (e t).1),
      (l.sup r).eq ((seen v).pairStack ((seen x).sup (seen y))) (fun t => (e t).2)⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
