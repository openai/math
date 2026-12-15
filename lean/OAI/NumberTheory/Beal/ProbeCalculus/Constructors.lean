module
public import OAI.NumberTheory.Beal.ProbeCalculus.Frames

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {A : Env X} {B : Env Y}

theorem AdditiveEnv.prod (ha : AdditiveEnv A) (hb : AdditiveEnv B) :
    AdditiveEnv (A.prod B) where
  add _ _ _ _ _ hx hy := ⟨ha.add hx.1 hy.1, hb.add hx.2 hy.2⟩
  neg _ _ _ hx := ⟨ha.neg hx.1, hb.neg hx.2⟩

theorem additiveEnv_atom (I : Sector) : AdditiveEnv (Env.atom I X) where
  add _ _ _ _ _ hx hy h := congrArg₂ _ (hx h) (hy h)
  neg _ _ _ hx h := congrArg _ (hx h)

theorem additiveEnv_pi {κ : Type} [Finite κ] {X : κ → Type}
    [∀ j, AddCommGroup (X j)] {A : ∀ j, Env (X j)}
    (h : ∀ j, AdditiveEnv (A j)) :
    AdditiveEnv (Env.pi A) where
  add _ _ _ _ _ hx hy j := (h j).add (hx j) (hy j)
  neg _ _ _ hx j := (h j).neg (hx j)

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}

theorem good_mono {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    {b : Body K X} {d e : ℝ} (h : Good b d) (k : d ≤ e) : Good b e :=
  ⟨h.sep,h.taps,h.neg.mono k,h.shear.mono k⟩

theorem valid_comap (hb : Valid L b) {f : ∀ i, Z i → X i}
    (add : ∀ i x y, f i (x+y) = f i x + f i y) (inj : ∀ i, Function.Injective (f i)) :
    Valid L (fun i => (b i).comap (f i)) :=
  ((weak hb).comap add).valid <| (valid_sep hb).mono fun _ hs => hs.comap (inj _)

theorem valid_pair (hb : Valid L b) (hb' : Valid L b')
    {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (addf : ∀ i x y, f i (x+y) = f i x + f i y)
    (addg : ∀ i x y, g i (x+y) = g i x + g i y)
    (inj : ∀ i x y, f i x = f i y → g i x = g i y → x = y) :
    Valid L (fun i => (b i).comap (f i) + (b' i).comap (g i)) := by
  apply (((weak hb).comap addf).add ((weak hb').comap addg)).valid
  filter_upwards [valid_sep hb, valid_sep hb'] with i hs hs'
  exact (((hs.encodes_comap _).add_right _).pair ((hs'.encodes_comap _).add_left _)).mono
    (fun x y e => inj i x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)

theorem valid_sum {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {b : ∀ j i, Body (L.lab i) (X j i)}
    (hb : ∀ j, Valid L (b j))
    {f : ∀ j i, Z i → X j i}
    (add : ∀ j i x y, f j i (x+y) = f j i x + f j i y)
    (inj : ∀ i x y, (∀ j, f j i x = f j i y) → x = y) :
    Valid L (fun i => ∑ j, (b j i).comap (f j i)) := by
  apply (weak_sum _ fun j => (weak (hb j)).comap (add j)).valid
  have hs : ∀ᶠ i in u, ∀ j, (b j i).Sep :=
    eventually_all.mpr fun j => valid_sep (hb j)
  filter_upwards [hs] with i hi
  let g (z : Z i) (j : κ) := f j i z
  have hg : Function.Injective g := fun x y e => inj i x y (congrFun e)
  simpa only [Body.comap_sum, Body.comap_comap, Function.comp_def, g] using (Body.sep_pi hi).comap hg

theorem valid_tap (s : ι → Plane) :
    Valid L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) :=
  (weak_tap s).valid <| Eventually.of_forall fun _ => Body.sep_tap _

theorem valid_shift [Costs] (hb : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  ((weak hb).shift s).valid <| (valid_sep hb).mono fun _ hs => hs.shift _

namespace Raw

abbrev ofBody (hb : Valid L b) : Raw L X where
  Y _ := Unit
  B _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := (b i).comap Prod.fst
  valid := valid_comap hb (fun _ _ _ => rfl)
    (fun _ _ _ e => Prod.ext e (Subsingleton.elim ..))

abbrev tap (s : ι → Plane) : Raw L X :=
  ofBody (valid_tap s)

abbrev shift [Costs] (P : Raw L X) (s : ι → Plane) : Raw L X :=
  { P with b := fun i => (P.b i).shift (s i), valid := valid_shift P.valid s }

abbrev prod (P : Raw L X) (Q : Raw L Y) :
    Raw L (fun i => X i × Y i) where
  Y i := P.Y i × Q.Y i
  B i := (P.B i).prod (Q.B i)
  addB i := (P.addB i).prod (Q.addB i)
  b i := (P.b i).comap (fun p => (p.1.1,p.2.1)) + (Q.b i).comap (fun p => (p.1.2,p.2.2))
  valid := by
    apply valid_pair P.valid Q.valid
    · intros; rfl
    · intros; rfl
    · intro i x y h k
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
      exact Prod.ext (Prod.ext h₁ k₁) (Prod.ext h₂ k₂)

abbrev pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    Raw L (fun i => ∀ j, X j i) where
  Y i := ∀ j, (P j).Y i
  B i := Env.pi (fun j => (P j).B i)
  addB _ := additiveEnv_pi (fun j => (P j).addB _)
  b i := ∑ j, ((P j).b i).comap (fun p => (p.1 j, p.2 j))
  valid := by
    apply valid_sum (fun j => (P j).valid)
    · intros; rfl
    · intro i x y h
      exact Prod.ext (funext fun j => (Prod.mk.inj (h j)).1)
        (funext fun j => (Prod.mk.inj (h j)).2)

end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
