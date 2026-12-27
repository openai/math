module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Category
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
The graph category is abelian. Direct diagram chases with numerator
elements give familiar criteria for zero arrows, monics, epics and exact
sequences. In particular a pair with image equal to kernel gives a lift along
the first map (if monic), or a descent along the second (if epic); the lifts
stay definable by existential projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open CategoryTheory Limits

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}

namespace Graph

def ker (f : X ⟶ Y) := f.code.ker
def ran (f : X ⟶ Y) := f.code.ran

variable (f : X ⟶ Y)

lemma mem_ker {x} : x ∈ f.ker ↔ f.r x 0 := .rfl
lemma mem_ran {y} : y ∈ f.ran ↔ ∃ x, f.r x y := .rfl

lemma le_ker : X.den ≤ f.ker := fun _ hx => f.trivial_pair hx Y.den.zero
lemma ker_le : f.ker ≤ X.num := fun _ hx => f.src hx
lemma le_ran : Y.den ≤ f.ran := fun _ hy => ⟨_, f.sat hy⟩
lemma ran_le : f.ran ≤ Y.num := by rintro y ⟨x, h⟩; exact f.tgt h

lemma ker_test {x y} (h : f.r x y) : x ∈ f.ker ↔ y ∈ Y.den := by
  constructor
  · intro hx; simpa using f.diff h hx
  · intro hy
    exact f.shift h (Y.den.sub Y.den.zero hy)

lemma zero_iff_ker : f = 0 ↔ X.num ≤ f.ker :=
  ⟨fun e => e ▸ fun _ => zero_r, fun h => ext fun _ hx => ⟨_, h hx, zero_r hx⟩⟩

lemma zero_iff_ran : f = 0 ↔ f.ran ≤ Y.den := by
  constructor
  · rintro rfl y ⟨_, h⟩; exact h.2
  · intro h
    refine ext fun x hx => ?_
    obtain ⟨y, hy⟩ := f.total hx
    exact ⟨y, hy, hx, h ⟨_, hy⟩⟩

lemma comp_zero_iff (g : Y ⟶ Z) : f ≫ g = 0 ↔ f.ran ≤ g.ker := by
  constructor
  · rintro h y ⟨x, hx⟩
    obtain ⟨z, hz⟩ := g.total (f.tgt hx)
    have e := comp_r hx hz
    rw [h, r_zero_iff] at e
    exact (g.ker_test hz).mpr e.2
  · intro h
    rw [zero_iff_ker]
    intro x hx
    obtain ⟨y, hy⟩ := f.total hx
    exact ⟨y, hy, h ⟨x, hy⟩⟩

lemma mono_of (h : f.ker ≤ X.den) : Mono f := by
  apply Preadditive.mono_of_cancel_zero
  intro W g hg
  exact g.zero_iff_ran.mpr (((g.comp_zero_iff f).mp hg).trans h)

lemma epi_of (h : Y.num ≤ f.ran) : Epi f := by
  apply Preadditive.epi_of_cancel_zero
  intro Z g hg
  exact g.zero_iff_ker.mpr (h.trans ((f.comp_zero_iff g).mp hg))

section

variable (X) (A : Cut M X.shape)

def incl (l : X.den ≤ A) (u : A ≤ X.num) :
    (⟨X.shape, A, X.den, l⟩ : Obj M) ⟶ X :=
  select _ _ .id (fun _ h => u h) (fun _ h => h)

def proj (l : X.den ≤ A) (u : A ≤ X.num) :
    X ⟶ (⟨X.shape, X.num, A, u⟩ : Obj M) :=
  select _ _ .id (fun _ h => h) (fun _ h => l h)

variable (l : X.den ≤ A) (u : A ≤ X.num)

lemma incl_r (x : X.arr) (hx : x ∈ A) : (incl X A l u).r x x := select_r _ _ _ hx
lemma proj_r (x : X.arr) (hx : x ∈ X.num) : (proj X A l u).r x x := select_r _ _ _ hx

lemma ran_incl : (incl X A l u).ran = A := by
  apply le_antisymm
  · rintro y ⟨x, hx, hd⟩
    change y - x ∈ X.den at hd
    simpa using A.add (l hd) hx
  · exact fun x hx => ⟨x, incl_r X A l u x hx⟩

lemma ker_proj : (proj X A l u).ker = A :=
  le_antisymm
    (fun x hx => ((proj X A l u).ker_test (proj_r X A l u x hx.1)).mp hx)
    (fun x hx => ((proj X A l u).ker_test (proj_r X A l u x (u hx))).mpr hx)

instance : Mono (incl X A l u) := mono_of _ fun x hx =>
  ((incl X A l u).ker_test (incl_r X A l u x hx.1)).mp hx

instance : Epi (proj X A l u) := epi_of _ fun x hx =>
  ⟨x, proj_r X A l u x hx⟩

end

lemma ker_mono [Mono f] : f.ker = X.den := by
  let g := incl X f.ker f.le_ker f.ker_le
  have e : g.ran = f.ker := ran_incl ..
  have h : g = 0 := by rw [← cancel_mono f, zero_comp, comp_zero_iff]; exact e.le
  exact le_antisymm (e ▸ g.zero_iff_ran.mp h) f.le_ker

lemma ran_epi [Epi f] : f.ran = Y.num := by
  let g := proj Y f.ran f.le_ran f.ran_le
  have e : g.ker = f.ran := ker_proj ..
  have h : g = 0 := by rw [← cancel_epi f, comp_zero, comp_zero_iff]; exact e.ge
  exact le_antisymm f.ran_le (e ▸ g.zero_iff_ker.mp h)

lemma ran_comp_le (g : Y ⟶ Z) : (f ≫ g).ran ≤ g.ran := by
  rintro z ⟨_, y, _, hy⟩
  exact ⟨y, hy⟩

lemma lift_mono [Mono f] (g : W ⟶ Y) (hle : g.ran ≤ f.ran) :
    ∃ h : W ⟶ X, h ≫ f = g := by
  let h : W ⟶ X := {
    r w x := ∃ y, g.r w y ∧ f.r x y
    code := by
      unfold Def₂
      refine Def.ex ?_
      exact (g.code.sel V.L.l .R).conj (f.code.sel V.L.r .R)
    src := by rintro _ _ ⟨_, hw, _⟩; exact g.src hw
    tgt := by rintro _ _ ⟨_, _, hx⟩; exact f.src hx
    total {w} hw := by
      obtain ⟨y, hy⟩ := g.total hw
      obtain ⟨x, hx⟩ := hle (show y ∈ g.ran from ⟨w, hy⟩)
      exact ⟨x, y, hy, hx⟩
    null := by
      rintro w x ⟨y, hy, hx⟩ hw
      rw [← f.ker_mono]
      exact (f.ker_test hx).mpr (g.null hy hw)
    sat hx := ⟨_, g.origin, f.trivial_pair hx Y.den.zero⟩ }
  refine ⟨h, ext fun w hw => ?_⟩
  obtain ⟨x, hx⟩ := h.total hw
  rcases hx with ⟨y, hy, hxy⟩
  exact ⟨y, ⟨x, ⟨y, hy, hxy⟩, hxy⟩, hy⟩

lemma desc_epi [Epi f] (g : X ⟶ Z) (hle : f.ker ≤ g.ker) :
    ∃ h : Y ⟶ Z, f ≫ h = g := by
  let h : Y ⟶ Z := {
    r y z := ∃ x, f.r x y ∧ g.r x z
    code := by
      unfold Def₂
      refine Def.ex ?_
      exact (f.code.sel .R V.L.l).conj (g.code.sel .R V.L.r)
    src := by rintro _ _ ⟨_, hy, _⟩; exact f.tgt hy
    tgt := by rintro _ _ ⟨_, _, hz⟩; exact g.tgt hz
    total {y} hy := by
      rw [← f.ran_epi] at hy
      obtain ⟨x, hx⟩ := hy
      obtain ⟨z, hz⟩ := g.total (f.src hx)
      exact ⟨z, x, hx, hz⟩
    null := by
      rintro y z ⟨x, hx, hz⟩ hy
      exact (g.ker_test hz).mp (hle ((f.ker_test hx).mpr hy))
    sat hz := ⟨_, f.origin, g.sat hz⟩ }
  refine ⟨h, ext fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := f.total hx
  obtain ⟨z, hz⟩ := g.total hx
  exact ⟨z, ⟨y, hy, x, hy, hz⟩, hz⟩

def isKernel (g : Y ⟶ Z) [Mono f] (h : f.ran = g.ker) :
    IsLimit (KernelFork.ofι f ((comp_zero_iff f g).mpr h.le)) :=
  KernelFork.IsLimit.ofι' _ _ fun k e =>
    Classical.indefiniteDescription _ (f.lift_mono k (((k.comp_zero_iff g).mp e).trans h.ge))

def isCokernel (g : Y ⟶ Z) [Epi g] (h : f.ran = g.ker) :
    IsColimit (CokernelCofork.ofπ g ((comp_zero_iff f g).mpr h.le)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun k e =>
    Classical.indefiniteDescription _ (g.desc_epi k (h.ge.trans ((f.comp_zero_iff k).mp e)))

local instance : HasKernels (Obj M) where
  has_limit f := ⟨⟨⟨_, isKernel (incl _ _ f.le_ker f.ker_le) f (ran_incl ..)⟩⟩⟩

local instance : HasCokernels (Obj M) where
  has_colimit f := ⟨⟨⟨_, isCokernel f (proj _ _ f.le_ran f.ran_le) (ker_proj ..).symm⟩⟩⟩

local instance : IsNormalMonoCategory (Obj M) where
  normalMonoOfMono f := ⟨⟨_, _, _, isKernel f (proj _ _ f.le_ran f.ran_le) (ker_proj ..).symm⟩⟩

local instance : IsNormalEpiCategory (Obj M) where
  normalEpiOfEpi f := ⟨⟨_, _, _, isCokernel (incl _ _ f.le_ker f.ker_le) f (ran_incl ..)⟩⟩

/-! ### Products -/

def product (X Y : Obj M) : Obj M where
  shape := X.shape.sum Y.shape
  num := X.num.pull .L ⊓ Y.num.pull .R
  den := X.den.pull .L ⊓ Y.den.pull .R
  le := fun _ h => ⟨X.le h.1, Y.le h.2⟩

def fst (X Y : Obj M) : product X Y ⟶ X :=
  select _ _ (V.L (J := Y.shape)) (fun _ h => h.1) (fun _ h => h.1)

def snd (X Y : Obj M) : product X Y ⟶ Y :=
  select _ _ (V.R (I := X.shape)) (fun _ h => h.2) (fun _ h => h.2)

variable {z : Arr M (X.shape.sum Y.shape)}

lemma fst_r (hz : z ∈ (product X Y).num) : (fst X Y).r z z.l := select_r _ _ _ hz
lemma snd_r (hz : z ∈ (product X Y).num) : (snd X Y).r z z.r := select_r _ _ _ hz

def lift (u : W ⟶ X) (v : W ⟶ Y) : W ⟶ product X Y where
  r w z := u.r w z.l ∧ v.r w z.r
  code := (u.code.sel .L V.R.l).conj (v.code.sel .L V.R.r)
  src h := u.src h.1
  tgt h := ⟨u.tgt h.1, v.tgt h.2⟩
  total hw := by
    obtain ⟨x, hx⟩ := u.total hw
    obtain ⟨y, hy⟩ := v.total hw
    exact ⟨x.pair y, hx, hy⟩
  null h hw := ⟨u.null h.1 hw, v.null h.2 hw⟩
  sat hz := ⟨u.sat hz.1, v.sat hz.2⟩

local instance : HasLimit (pair X Y) := by
  refine ⟨⟨⟨_, BinaryFan.IsLimit.mk (BinaryFan.mk (fst X Y) (snd X Y)) lift ?_ ?_ ?_⟩⟩⟩
  · intro W u v
    refine ext fun w hw => ?_
    obtain ⟨z, hz⟩ := (lift u v).total hw
    exact ⟨_, ⟨z, hz, fst_r ((lift u v).tgt hz)⟩, hz.1⟩
  · intro W u v
    refine ext fun w hw => ?_
    obtain ⟨z, hz⟩ := (lift u v).total hw
    exact ⟨_, ⟨z, hz, snd_r ((lift u v).tgt hz)⟩, hz.2⟩
  · rintro W _ _ m rfl rfl
    refine ext fun w hw => ?_
    obtain ⟨z, hz⟩ := m.total hw
    exact ⟨z, hz, ⟨z, hz, fst_r (m.tgt hz)⟩, z, hz, snd_r (m.tgt hz)⟩

lemma isZero_iff : IsZero X ↔ X.num = X.den := by
  rw [IsZero.iff_id_eq_zero, zero_iff_ker, ker_mono]
  exact ⟨(le_antisymm · X.le), fun e => e.le⟩

local instance : HasZeroObject (Obj M) :=
  ⟨⟨⟨.one, ⊥, ⊥, le_rfl⟩, isZero_iff.mpr rfl⟩⟩

local instance : HasBinaryProducts (Obj M) := hasBinaryProducts_of_hasLimit_pair _

instance : Abelian (Obj M) where
  has_finite_products := hasFiniteProducts_of_has_binary_and_terminal

end Graph
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
