module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Rereduce

/-!
# Parallax

If two readings agree after passage to a common stage on all washed cuts
and structural arrows, they agree on every specialized arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

section

variable {C D : Ac.{0}} [Abel C] [Abel D] {Z X Y Z' X' Y' : C}

/-- A cut on Z depicting the graph under two projections. -/
structure Image (p : Mor Z X) (q : Mor Z Y) (f : Mor X Y) (g : Sb Z) : Prop where
  total : p.push g = ⊤
  valid : g ≤ (p ≫ₐ f - q).ker

namespace Image

variable {p : Mor Z X} {q : Mor Z Y} {f : Mor X Y} {g}

theorem eq (h : Image p q f g) {z} (hz : z ∈ g) : f (p z) = q z := by
  have e := Mor.mem_ker.mp (h.valid hz)
  rwa [Mor.sub_apply, Mor.seq_apply, sub_eq_zero] at e

theorem map {F : AF C D} (ex : F.Exact) (h : Image p q f g) :
    Image (F.map p) (F.map q) (F.map f) (F.sub g) where
  total := by rw [← ex.sub_push, h.total, AF.sub_top]
  valid := by rw [← AF.map_seq, ← AF.map_sub, ← ex.sub_ker]; exact F.sub_mono h.valid

theorem commute {p' : Mor Z' X'} {q' : Mor Z' Y'} {f' : Mor X' Y'} {g'}
    (h : Image p q f g) (h' : Image p' q' f' g')
    {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'}
    (a : p ≫ₐ i = k ≫ₐ p') (b : q ≫ₐ j = k ≫ₐ q')

    (e : k.push g ≤ g') :
    f ≫ₐ j = i ≫ₐ f' := by
  refine Mor.ext fun x => ?_
  have hx : x ∈ p.push g := h.total.symm ▸ (show x ∈ (⊤ : Sb X) from trivial)
  obtain ⟨z,hz,rfl⟩ := Mor.mem_push.mp hx
  rw [Mor.seq_apply, Mor.seq_apply, h.eq hz, ← Mor.seq_apply, b, Mor.seq_apply, ← Mor.seq_apply p,
    a, Mor.seq_apply, h'.eq (e (Mor.mem_push.mpr ⟨_,hz,rfl⟩))]

end Image
end

private theorem image_graph {C D : Ac.{0}} [Abel D] {X Y : C} (F : AF C D)
    (f : Mor (F X) (F Y)) :
    Image (F.map bip.fst) (F.map bip.snd) f (F.graphSb f) where
  total := by
    refine top_unique fun x _ => Mor.mem_push.mpr ⟨F.pair x (f x), F.pair_mem_graphSb.mpr rfl, ?_⟩
    simp
  valid := fun _ h => Mor.mem_ker.mpr <| by
    rw [Mor.sub_apply, Mor.seq_apply, F.mem_graphSb.mp h, sub_self]

open Cloud Depths

variable [Wires.ExtensionKit.{0,0}]

private theorem tint_image {A B : Cloud} {w : Width}
    {F : AF A.N B.N} (s : A.Spree B F) {X Y : A.N}
    {f} {g : Mor (B.W.aperture w (F X)) (B.W.aperture w (F Y))}
    (h : s.Rel w f (long g)) :
    Image ((F.seq (B.W.aperture w)).map bip.fst)
      ((F.seq (B.W.aperture w)).map bip.snd) g
      (s.tintWash w (bip X Y)
        ((A.spread w (bip X Y)).symm ((A.W.eval w).graphSb f))) := by

  have hg := image_graph (F.seq (B.W.eval w)) (long g)
  have r : s.sp ((A.W.eval w).graphSb f) = _ := h
  constructor
  · apply (B.spread w (F X)).injective
    erw [spread_push, s.spread_tintWash, OrderIso.apply_symm_apply, OrderIso.map_top, r]
    exact hg.total
  · apply (B.spread w (F (bip X Y))).le_iff_le.mp
    erw [spread_ker, s.spread_tintWash, OrderIso.apply_symm_apply, r]
    exact hg.valid

variable [Serre.Available.{0}]

section
variable {J : Type} {V : UFrame J} {C : J → Ac.{0}} [∀ j, Abel (C j)]
omit [Wires.ExtensionKit.{0,0}] in
private theorem assemble_image (P : ULPlan V C) (Z X Y : P.cat)
    (p : ∀ j, Mor (Z.rep j) (X.rep j)) (q : ∀ j, Mor (Z.rep j) (Y.rep j))
    (f : ∀ j, Mor (X.rep j) (Y.rep j)) (g : ∀ j, Sb (Z.rep j))
    (h : ∀ᶠ j in V.f, Image (p j) (q j) (f j) (g j)) :
    Image (P.map Z X p) (P.map Z Y q) (P.map X Y f) (P.sub Z g) where
  total := by
    rw [← ULPlan.sub_push, ← P.sub_top X]
    exact P.sub_congr_ae _ (h.mono fun _ i => i.total)
  valid := by
    rw [← ULPlan.map_seq, ← ULPlan.map_sub, ← ULPlan.sub_ker]
    exact P.sub_mono_ae _ (h.mono fun _ i => i.valid)

end

variable {I : Type}

abbrev Shape (A : I → Cloud) := ∀ i, (A i).N

/-- One choice of probe per year, over a map r back to the indexing
set of the original assets. Carries the factor to use on output.
Only the bare spree, no legality medium, is needed. -/
structure Ray (A : I → Cloud) (W : I → Width) where
  J : Type
  V : UFrame J
  r : J → I
  B : J → Cloud
  [q : ∀ j, QLinear (B j).C]
  m : Sky B V (W ∘ r)
  F : ∀ j, AF (A (r j)).N (B j).N
  s : ∀ j, (A (r j)).Spree (B j) (F j)

attribute [instance] Ray.q

variable {A : I → Cloud} {W : I → Width}

namespace Ray
variable (v : Ray A W) (X Y : Shape A)

abbrev through (j) := (v.F j).seq ((v.B j).W.aperture (W (v.r j)))

abbrev obj := v.m.obj fun j => v.through j (X (v.r j))
abbrev Cells := ∀ j, Mor (v.through j (X (v.r j))) (v.through j (Y (v.r j)))
abbrev arrow (f : v.Cells X Y) := v.m.plan.map (v.obj X) (v.obj Y) f

def line (f : ∀ i, Mor (X i) (Y i)) :=
  v.arrow X Y fun j => (v.through j).map (f (v.r j))

/-- Pointwise arrows took the indicated values under specialization. -/
def Records (f : ∀ i, Mor ((A i).W.eval (W i) (X i)) ((A i).W.eval (W i) (Y i)))
    (g : v.Cells X Y) :=
  ∀ᶠ j in v.V.f, (v.s j).Rel (W (v.r j)) (f (v.r j)) (long (g j))

def wash (p : ∀ i, Sb ((A i).W.aperture (W i) (X i))) :=
  v.m.plan.sub (v.obj X) fun j => (v.s j).tintWash (W (v.r j)) _ (p (v.r j))

variable {v X Y}

private theorem Records.image {f g} (h : v.Records X Y f g) :
    let Z : Shape A := fun i => bip (X i) (Y i)
    Image (v.line Z X (fun _ => bip.fst)) (v.line Z Y (fun _ => bip.snd)) (v.arrow X Y g)
      (v.wash Z (fun i =>
        ((A i).spread (W i) _).symm (((A i).W.eval _).graphSb (f i)))) := by
  apply assemble_image
  exact h.mono fun _ hj => tint_image _ hj

end Ray

variable (v z : Ray A W)
  {D : Ac.{0}} [Abel D] (F : AF v.m.plan.cat D) (G : AF z.m.plan.cat D)

/-- Identification of two readings, tested on structural arrows and washed cuts. -/
structure Parallax where
  iso (X) : IsoA (F (v.obj X)) (G (z.obj X))
  natural (X Y f) :
    F.map (v.line X Y f) ≫ₐ (iso Y).hom =
      (iso X).hom ≫ₐ G.map (z.line X Y f)
  wash (X p) :
    (iso X).hom.push (F.sub (v.wash X p)) = G.sub (z.wash X p)

variable {v z F G}

/-- Naturality for specialized arrows. -/
theorem Parallax.commute (q : Parallax v z F G) (a : F.Exact) (b : G.Exact)
    {X Y : Shape A} {f g g'} (h : v.Records X Y f g) (h' : z.Records X Y f g') :
    F.map (v.arrow X Y g) ≫ₐ (q.iso Y).hom = (q.iso X).hom ≫ₐ G.map (z.arrow X Y g') :=
  (h.image.map a).commute (h'.image.map b) (q.natural ..) (q.natural ..) (q.wash ..).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
