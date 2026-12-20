module

public import OAI.NumberTheory.BSD.C02.Mosaic.Control

/-!
# A single linear semantics for points under arbitrary caps

The lattice of capped points is exhausted by images from boxes. To
avoid clumsy compatibility of the possibly differently coordinated
representations on different boxes, we use a product of vector spaces
and the subspace of sequences *eventually* satisfying a point. This
will preserve the necessary finite structure globally.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Filter Atom Win
variable {F : Frame}

structure Exhaustion (F : Frame) where
  row : Atom F → Stack.{1}
  [lat (a I) : Lattice (row a I)]
  ctrl {a b} {I : Slots} : (I → Move a b) → row a I → row b I
  mix {a} {I : Slots} : I.GLQ → row a I → row a I
  W : ℕ → Suite F
  incl (n a) : ((W n).tiles.row a).Hom (row a)
  inj (n a I) : Function.Injective ((incl n a).app I)
  inf {n a I} (p q : (W n).tiles.row a I) :
    (incl n a).app I (p ⊓ q) = (incl n a).app I p ⊓ (incl n a).app I q
  sup {n a I} (p q : (W n).tiles.row a I) :
    (incl n a).app I (p ⊔ q) = (incl n a).app I p ⊔ (incl n a).app I q
  incl_ctrl {n a b} {I : Slots} (u : I → Move a b) (p : (W n).tiles.row a I) :
    (incl n b).app I ((W n).tiles.ctrl u p) = ctrl u ((incl n a).app I p)
  incl_mix {n a} {I : Slots} (g : I.GLQ) (p : (W n).tiles.row a I) :
    (incl n a).app I (Tiles.Mixing.mix g p) = mix g ((incl n a).app I p)
  covers {a I} (p : row a I) : ∀ᶠ n in atTop, p ∈ Set.range ((incl n a).app I)

namespace Exhaustion
attribute [instance] lat
variable (E : Exhaustion F) {a b : Atom F} {I J : Slots}

@[implicit_reducible]
def assign : Assign F where
  V a := ∀ n, (E.W n).tiles.A.V a
  mv u := LinearEquiv.piCongrRight (fun n => (E.W n).tiles.A.mv u)
  mv_id a := by ext; simp
  mv_trans u v := by ext; simp [Assign.mv_trans]

def atN (p : E.row a I) (n : ℕ) : (E.W n).tiles.row a I :=
  Function.invFun ((E.incl n a).app I) p

theorem atN_incl (n : ℕ) (p : (E.W n).tiles.row a I) :
    E.atN ((E.incl n a).app I p) n = p := Function.leftInverse_invFun (E.inj ..) _

theorem event (p : E.row a I) : ∀ᶠ n in atTop, (E.incl n a).app I (E.atN p n) = p := by
  filter_upwards [E.covers p]
  rintro n ⟨p,rfl⟩
  rw [E.atN_incl]

abbrev vec (a) (I : Slots) (n : ℕ) := I → (E.W n).tiles.A.V a

def eval (n : ℕ) : E.assign.V a →ₗ[ℚ] (E.W n).tiles.A.V a := LinearMap.proj n

def sectionAt (n : ℕ) : (I → E.assign.V a) →ₗ[ℚ] E.vec a I n where
  toFun s i := s i n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def collect (s : ∀ n, E.vec a I n) : I → E.assign.V a := fun i n => s n i

theorem sectionAt_collect (s : ∀ n, E.vec a I n) (n) :
    E.sectionAt n (E.collect s) = s n := rfl

def sub (p : E.row a I) (n : ℕ) : Submodule ℚ (E.vec a I n) :=
  ((E.W n).tiles.code a).enc (E.atN p n)

def enc (p : E.row a I) : Submodule ℚ (I → E.assign.V a) where
  carrier := {s | ∀ᶠ n in atTop, E.sectionAt n s ∈ E.sub p n}
  zero_mem' := .of_forall fun n => by simp
  add_mem' {s t} h k := by
    filter_upwards [h,k] with n hn kn
    rw [map_add]
    exact Submodule.add_mem _ hn kn
  smul_mem' r s h := by
    filter_upwards [h] with n hn
    rw [map_smul]
    exact Submodule.smul_mem _ _ hn

theorem mem_enc (p : E.row a I) (s) :
    s ∈ E.enc p ↔ ∀ᶠ n in atTop, E.sectionAt n s ∈ E.sub p n := Iff.rfl

theorem le_of_enc_le (p q : E.row a I) (h : E.enc p ≤ E.enc q) : p ≤ q := by
  have ex (n) : ∃ s ∈ E.sub p n, (s ∈ E.sub q n → E.sub p n ≤ E.sub q n) := by
    by_cases le : E.sub p n ≤ E.sub q n
    · exact ⟨0,Submodule.zero_mem _,fun _ => le⟩
    · rw [SetLike.le_def] at le
      push Not at le
      obtain ⟨s,hs,k⟩ := le
      exact ⟨s,hs,fun t => (k t).elim⟩
  choose s hs he using ex
  have ht := (E.mem_enc q (E.collect s)).mp (h ((E.mem_enc ..).mpr (.of_forall hs)))
  obtain ⟨n,hp,hq,hn⟩ := ((E.event p).and ((E.event q).and ht)).exists
  have hle : E.atN p n ≤ E.atN q n := (Tiles.code_le ..).mp (he n hn)
  rw [← hp,← hq,← inf_eq_left,← E.inf,inf_eq_left.mpr hle]

theorem mem_enc' (p : E.row a I) (r : ∀ n, (E.W n).tiles.row a I)
    (hr : ∀ᶠ n in atTop, (E.incl n a).app I (r n) = p) (s) :
    s ∈ E.enc p ↔ ∀ᶠ n in atTop, E.sectionAt n s ∈ ((E.W n).tiles.code a).enc (r n) := by
  rw [E.mem_enc]
  apply eventually_congr
  filter_upwards [hr] with n hn
  rw [sub, ← hn,E.atN_incl]

def code (a : Atom F) : (E.row a).Code (E.assign.V a) where
  enc := E.enc
  inj _ _ _ h := le_antisymm (E.le_of_enc_le _ _ h.le) (E.le_of_enc_le _ _ h.ge)
  perm e p s := by
    rw [E.mem_enc' _ (fun n => ((E.W n).tiles.row _).perm e (E.atN p n)), E.mem_enc]
    · simp only [Stack.Code.perm]
      rfl
    · filter_upwards [E.event p] with n hn
      rw [Stack.Hom.perm,hn]
  block p s := by
    rw [E.mem_enc' _ (fun n => ((E.W n).tiles.row _).block (fun i => E.atN (p i) n))]
    · simp only [E.mem_enc]
      rw [← eventually_all]
      exact eventually_congr (.of_forall fun n => ((E.W n).tiles.code a).block _ _)
    · filter_upwards [eventually_all.mpr fun i => E.event (p i)] with n hn
      simp only [Stack.Hom.block,hn]

theorem cat (a : Atom F) : (E.row a).HasCat := by
  apply (E.code a).hasCat
  intro I J K f p
  obtain ⟨n,h⟩ := (eventually_all.mpr fun i => E.event (p i)).exists
  have t := ((E.W n).tiles.row _).test_cat f (fun i => E.atN (p i) n)
  have t' := (E.incl n a).test t
  simp only [h] at t'
  exact ⟨_,t'⟩

theorem ctrl_enc (u : I → Move a b) (p : E.row a I) (s) :
    s ∈ E.enc (E.ctrl u p) ↔ (fun i => (E.assign.mv (u i)).symm (s i)) ∈ E.enc p := by
  rw [E.mem_enc' _ (fun n => (E.W n).tiles.ctrl u (E.atN p n)), E.mem_enc]
  · simp only [Tiles.code_ctrl]; rfl
  · exact (E.event p).mono (by intro n hn; rw [E.incl_ctrl,hn])

theorem enc_inf (p q : E.row a I) : E.enc (p ⊓ q) = E.enc p ⊓ E.enc q := by
  ext s
  rw [E.mem_enc' _ (fun n => E.atN p n ⊓ E.atN q n)]
  · simp only [Tiles.code_inf,Submodule.mem_inf,eventually_and,E.mem_enc,sub]
  · filter_upwards [E.event p,E.event q] with n hp hq
    rw [E.inf,hp,hq]

theorem enc_sup (p q : E.row a I) : E.enc (p ⊔ q) = E.enc p ⊔ E.enc q := by
  have mono : Monotone (E.enc (a:=a) (I:=I)) := by
    intro x y h
    rw [← inf_eq_left,← E.enc_inf,inf_eq_left.mpr h]
  refine le_antisymm ?_ (sup_le (mono le_sup_left) (mono le_sup_right))
  intro s hs
  rw [E.mem_enc' _ (fun n => E.atN p n ⊔ E.atN q n)] at hs
  swap
  · filter_upwards [E.event p,E.event q] with n hp hq
    rw [E.sup,hp,hq]
  let P := fun n => E.sectionAt n s ∈ E.sub p n ⊔ E.sub q n
  have h : ∀ᶠ n in atTop, P n := hs.mono (by
    intro n hn
    rw [Tiles.code_sup] at hn
    exact hn)
  have ex (n) : ∃ t, P n → t ∈ E.sub p n ∧ E.sectionAt n s - t ∈ E.sub q n := by
    by_cases k : P n
    · obtain ⟨t,ht,u,hu,e⟩ := Submodule.mem_sup.mp k
      exact ⟨t,fun _ => ⟨ht,by rwa [← e,add_sub_cancel_left]⟩⟩
    · exact ⟨0,fun p => (k p).elim⟩
  choose t ht using ex
  rw [Submodule.mem_sup]
  refine ⟨E.collect t, (E.mem_enc ..).mpr (h.mono fun n k => (ht n k).1),
    s-E.collect t, (E.mem_enc ..).mpr (h.mono ?_), add_sub_cancel ..⟩
  intro n k
  rw [map_sub,E.sectionAt_collect]
  exact (ht n k).2

@[implicit_reducible]
def tiles : Tiles F where
  row := E.row
  cat := E.cat
  ctrl := E.ctrl
  A := E.assign
  code := E.code
  code_ctrl := E.ctrl_enc
  code_inf := E.enc_inf
  code_sup := E.enc_sup

theorem sectionAt_act (M : Matrix I I ℚ) (s : I → E.assign.V a) (n : ℕ) :
    E.sectionAt n (act _ M s) = act _ M (E.sectionAt n s) :=
  funext fun i => act_map (E.eval n) M s i

theorem enc_mix (g : I.GLQ) (p : E.row a I) :
    E.enc (E.mix g p) = (Box.subspaces _).mix I g (E.enc p) := by
  ext s
  rw [E.mem_enc' _ (fun n => Tiles.Mixing.mix g (E.atN p n)), Box.mem_mix, E.mem_enc]
  · refine eventually_congr (.of_forall fun n => ?_)
    rw [Tiles.Mixing.enc,E.sectionAt_act]
    exact Box.mem_mix ..
  · exact (E.event p).mono fun n hn => by rw [E.incl_mix,hn]

instance : E.tiles.Mixing where
  mix := E.mix
  enc := E.enc_mix

end Exhaustion
end OAI.NumberTheory.BSD.C02.Mosaic
