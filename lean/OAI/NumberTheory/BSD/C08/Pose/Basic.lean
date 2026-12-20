module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Presenting an interval

A pose of X in A presents X as an interval in A. Equivalently an epimorphism
`π : A → bar` and a monomorphism `ι : X → bar` to common target: upper
endpoint (`hi`) preimage of X, lower (`lo`) kernel of π. `Coin`: two elements
(a : A) and (x : X) coincide mod lo. `pre`: cut preimage. `part`: restrict
a cut of A to the interval (intersect hi, project).

`P.Desc Q f g`: f respects endpoints and descends to g on intervals.
`P.Adm Q f`: respects endpoints. Such f descends uniquely.

Purely algebraic Stage API for C08. See Bundle Pose for the same
notions with generic cuts of arithmetic bundles and rationality.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

/-- A presentation of X as a subquotient (interval) of A. -/
structure Pose {C : Stage} (A X : C.Obj) where
  bar : C.Obj
  π : A ⟶ₒ bar
  ι : X ⟶ₒ bar
  surjective : Function.Surjective π
  injective : Function.Injective ι

namespace Pose

variable {C : Stage} {A X B Y D Z : C.Obj}
variable (P : A.Pose X)

/-- The element a represents x. -/
def Coin (a : A) (x : X) : Prop := P.π a = P.ι x

def pre (U : X.Cut) : A.Cut := P.π.comap (P.ι.map U)

def lo : A.Cut := P.pre ⊥

def hi : A.Cut := P.pre ⊤

def part (V : A.Cut) : X.Cut := P.ι.comap (P.π.map V)

theorem coin (x : X) : ∃ a, P.Coin a x := P.surjective _

theorem mem_pre (U : X.Cut) {a : A} :
    a ∈ P.pre U ↔ ∃ x ∈ U, P.Coin a x := by
  rw [pre, Hom.mem_comap, Hom.mem_map]
  simp only [Coin, @eq_comm _ (P.π a)]

theorem mem_hi {a : A} : a ∈ P.hi ↔ ∃ x, P.Coin a x := by
  simp [hi, mem_pre]

theorem mem_lo {a : A} : a ∈ P.lo ↔ P.Coin a 0 := by
  simp [lo, mem_pre]

theorem mem_part (V : A.Cut) {x : X} :
    x ∈ P.part V ↔ ∃ a ∈ V, P.Coin a x := Hom.mem_map

theorem Coin.unique {P : A.Pose X} {a : A} {x y : X}
    (hx : P.Coin a x) (hy : P.Coin a y) : x = y :=
  P.injective (Eq.trans (Eq.symm hx) hy)

section
variable {P} {a : A} {x : X} (h : P.Coin a x)
include h

theorem Coin.mem_pre_iff (U : X.Cut) : a ∈ P.pre U ↔ x ∈ U := by
  rw [mem_pre]
  exact ⟨fun ⟨_,hy,h'⟩ => h'.unique h ▸ hy, fun hx => ⟨x,hx,h⟩⟩

theorem Coin.mem_hi : a ∈ P.hi := P.mem_hi.mpr ⟨_,h⟩

end

theorem pre_bot : P.pre ⊥ = P.lo := rfl
theorem pre_top : P.pre ⊤ = P.hi := rfl

theorem ker_π : P.π.ker = P.lo := by simp [lo, pre]

theorem hi_eq : P.hi = P.π.comap P.ι.range := rfl

theorem pre_mono : Monotone P.pre := P.π.comap_mono.comp P.ι.map_mono
theorem part_mono : Monotone P.part := P.ι.comap_mono.comp P.π.map_mono

theorem le_pre (U : X.Cut) : P.lo ≤ P.pre U := P.pre_mono bot_le
theorem pre_le (U : X.Cut) : P.pre U ≤ P.hi := P.pre_mono le_top
theorem le : P.lo ≤ P.hi := P.pre_le _

theorem map_pre (U : X.Cut) : P.π.map (P.pre U) = P.ι.map U :=
  Hom.map_comap_of_surjective P.surjective _

@[simp] theorem part_pre (U : X.Cut) : P.part (P.pre U) = U := by
  rw [part, map_pre, Hom.comap_map_of_injective P.injective]

theorem pre_part (V : A.Cut) : P.pre (P.part V) = P.hi ⊓ (P.lo ⊔ V) := by
  rw [pre, part, Hom.map_comap, Hom.comap_inf, Hom.comap_map, ker_π]
  rfl

theorem pre_part' (V : A.Cut) : P.pre (P.part V) = P.lo ⊔ (V ⊓ P.hi) := by
  rw [pre, part, Hom.map_comap, inf_comm, ← Hom.map_inf_comap, Hom.comap_map, ker_π]
  rfl

theorem pre_part_of_le {V : A.Cut} (h₁ : P.lo ≤ V) (h₂ : V ≤ P.hi) :
    P.pre (P.part V) = V := by
  rw [pre_part, sup_eq_right.mpr h₁, inf_eq_right.mpr h₂]

theorem pre_injective : Function.Injective P.pre := Function.LeftInverse.injective P.part_pre

@[simp] theorem pre_le_pre (U V : X.Cut) : P.pre U ≤ P.pre V ↔ U ≤ V :=
  ⟨fun h => by simpa using P.part_mono h, fun h => P.pre_mono h⟩

theorem pre_inf (U V : X.Cut) : P.pre (U ⊓ V) = P.pre U ⊓ P.pre V := by
  have h := P.ι.map_inf_comap U (P.ι.map V)
  rw [Hom.comap_map_of_injective P.injective] at h
  rw [pre, h]
  rfl

theorem pre_sup (U V : X.Cut) : P.pre (U ⊔ V) = P.pre U ⊔ P.pre V := by
  rw [pre, Hom.map_sup, ← map_pre P V, Hom.comap_sup_map]
  rfl

theorem len_pre (U : X.Cut) : len (P.pre U) = len U + len P.lo := by
  rw [← P.π.rank, map_pre, ker_π, Hom.len_map_of_injective P.injective,
    inf_eq_right.mpr (P.le_pre _)]

theorem len_hi : len P.hi = X.vol + len P.lo := P.len_pre ⊤

theorem gap_pre (U V : X.Cut) : gap (P.pre U) (P.pre V) = gap U V := by
  rw [gap_eq, ← pre_inf, len_pre, len_pre, add_sub_add_right_eq_sub, gap_eq]

theorem len_part (V : A.Cut) : len (P.part V) = gap (V ⊓ P.hi) P.lo := by
  rw [gap_eq_sup, sup_comm, ← pre_part', len_pre, add_sub_cancel_right]

variable (Q : B.Pose Y)

def Desc (f : A ⟶ₒ B) (g : X ⟶ₒ Y) : Prop :=
  ∀ ⦃a x⦄, P.Coin a x → Q.Coin (f a) (g x)

structure Adm (f : A ⟶ₒ B) : Prop where
  lo : f.map P.lo ≤ Q.lo
  hi : f.map P.hi ≤ Q.hi

namespace Desc
variable {P Q} {R : D.Pose Z} {f : A ⟶ₒ B} {g : X ⟶ₒ Y}

theorem of_square (j : P.bar ⟶ₒ Q.bar)
    (hf : Q.π.comp f = j.comp P.π) (hg : Q.ι.comp g = j.comp P.ι) :
    P.Desc Q f g := by
  intro a x h
  change (Q.π.comp f) a = (Q.ι.comp g) x
  rw [hf, hg]
  exact congrArg j h

theorem id (P : A.Pose X) : P.Desc P A.id X.id := fun _ _ h => h

theorem comp {f' : B ⟶ₒ D} {g' : Y ⟶ₒ Z}
    (d' : Q.Desc R f' g') (d : P.Desc Q f g) :
    P.Desc R (f'.comp f) (g'.comp g) :=
  fun _ _ h => d' (d h)

theorem zero (P : A.Pose X) (Q : B.Pose Y) : P.Desc Q 0 0 := by
  intro _ _ _; simp [Coin]

theorem add {f' : A ⟶ₒ B} {g' : X ⟶ₒ Y}
    (d : P.Desc Q f g) (d' : P.Desc Q f' g') :
    P.Desc Q (f+f') (g+g') := by
  intro a x h
  simpa [Coin] using congrArg₂ (· + ·) (d h) (d' h)

variable (d : P.Desc Q f g)
include d

theorem unique {g' : X ⟶ₒ Y} (d' : P.Desc Q f g') : g = g' := by
  ext x
  obtain ⟨_,h⟩ := P.coin x
  exact (d h).unique (d' h)

theorem map_le (U V) : g.map U ≤ V ↔ f.map (P.pre U) ≤ Q.pre V := by
  rw [Hom.map_le, Hom.map_le]
  constructor
  · intro h a ha
    obtain ⟨x,hx,e⟩ := (P.mem_pre U).mp ha
    exact ((d e).mem_pre_iff V).mpr (h hx)
  · intro h x hx
    obtain ⟨a,e⟩ := P.coin x
    exact ((d e).mem_pre_iff V).mp (h ((e.mem_pre_iff U).mpr hx))

theorem adm : P.Adm Q f :=
  ⟨(d.map_le ⊥ ⊥).mp (by simp), (d.map_le ⊤ ⊤).mp le_top⟩

theorem pre_comap (V) :
    P.pre (g.comap V) = P.hi ⊓ f.comap (Q.pre V) := by
  ext a
  rw [P.mem_pre, Cut.mem_inf, P.mem_hi, Hom.mem_comap]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨⟨x,e⟩, ((d e).mem_pre_iff V).mpr hx⟩,
    fun ⟨⟨x,e⟩,he⟩ => ⟨x, ((d e).mem_pre_iff V).mp he, e⟩⟩

theorem pre_ker : P.pre g.ker = P.hi ⊓ f.comap Q.lo := d.pre_comap ⊥

theorem map (U) : g.map U = Q.part (f.map (P.pre U)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [d.map_le, ← Q.pre_le_pre, Q.pre_part',
    inf_eq_left.mpr ((f.map_mono (P.pre_le U)).trans d.adm.hi),
    sup_le_iff, and_iff_right (Q.le_pre V)]

theorem pre_map (U) :
    Q.pre (g.map U) = Q.lo ⊔ f.map (P.pre U) := by
  rw [d.map, Q.pre_part',
    inf_eq_left.mpr ((f.map_mono (P.pre_le U)).trans d.adm.hi)]

theorem pre_range : Q.pre g.range = Q.lo ⊔ f.map P.hi := d.pre_map ⊤

end Desc

theorem exists_bar (f : A ⟶ₒ B) (h : f.map P.lo ≤ Q.lo) :
    ∃ j : P.bar ⟶ₒ Q.bar, Q.π.comp f = j.comp P.π := by
  choose s hs using P.surjective
  let j (x) := Q.π (f (s x))
  have he (a : A) : j (P.π a) = Q.π (f a) := by
    dsimp [j]
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← Hom.mem_ker, ker_π]
    apply Hom.map_le.mp h
    rw [← P.ker_π, Hom.mem_ker, map_sub, hs, sub_self]
  have hj : IsHom P.bar Q.bar j :=
    IsHom.of_comp_surjective P.π P.surjective (by
      simp only [he]
      exact (Q.π.comp f).isHom)
  exact ⟨⟨j, hj⟩, Hom.ext fun a => (he a).symm⟩

def descBar (f : A ⟶ₒ B) (h : f.map P.lo ≤ Q.lo) : P.bar ⟶ₒ Q.bar :=
  (P.exists_bar Q f h).choose

theorem descBar_π (f : A ⟶ₒ B) (h : f.map P.lo ≤ Q.lo) :
    Q.π.comp f = (P.descBar Q f h).comp P.π :=
  (P.exists_bar Q f h).choose_spec

theorem Desc.square {P : A.Pose X} {Q : B.Pose Y} {f : A ⟶ₒ B} {g : X ⟶ₒ Y}
    (d : P.Desc Q f g) : ∃ j : P.bar ⟶ₒ Q.bar,
      Q.π.comp f = j.comp P.π ∧ Q.ι.comp g = j.comp P.ι := by
  obtain ⟨j,hj⟩ := P.exists_bar Q f d.adm.lo
  refine ⟨j,hj, Hom.ext fun x => ?_⟩
  obtain ⟨a,e⟩ := P.coin x
  calc (Q.ι.comp g) x
      _ = (Q.π.comp f) a := Eq.symm (d e)
      _ = (j.comp P.π) a := by rw [hj]
      _ = _ := congrArg j e

theorem exists_desc (f : A ⟶ₒ B) (h : P.Adm Q f) : ∃ g, P.Desc Q f g := by
  obtain ⟨j,hj⟩ := P.exists_bar Q f h.lo
  have mem (x : X) : (j.comp P.ι) x ∈ Q.ι.range := by
    obtain ⟨a,e⟩ := P.coin x
    rw [show (j.comp P.ι) x = (j.comp P.π) a from congrArg j (Eq.symm e), ← hj]
    exact Hom.map_le.mp h.hi e.mem_hi

  choose g hg using fun x => Hom.mem_range.mp (mem x)
  have gh : IsHom X Y g :=
    IsHom.of_comp_injective Q.ι Q.injective (by
      simp only [hg]
      exact (j.comp P.ι).isHom)
  exact ⟨⟨g,gh⟩, Desc.of_square j hj (Hom.ext hg)⟩

def desc (f : A ⟶ₒ B) (h : P.Adm Q f) : X ⟶ₒ Y :=
  (P.exists_desc Q f h).choose

theorem desc_spec (f : A ⟶ₒ B) (h : P.Adm Q f) : P.Desc Q f (P.desc Q f h) :=
  (P.exists_desc Q f h).choose_spec

/-- Full interval. -/
@[implicit_reducible] def full (A : C.Obj) : A.Pose A :=
  ⟨A, A.id, A.id, Function.surjective_id, Function.injective_id⟩

@[simp] theorem full_pre (U : A.Cut) : (full A).pre U = U := by simp [full, pre]

theorem Desc.full (f : A ⟶ₒ B) : (full A).Desc (full B) f f :=
  fun _ _ h => congrArg f h

@[implicit_reducible] def prod : (A ×ₒ B).Pose (X ×ₒ Y) where
  bar := P.bar ×ₒ Q.bar
  π := P.π.prodMap Q.π
  ι := P.ι.prodMap Q.ι
  surjective := P.surjective.prodMap Q.surjective
  injective := P.injective.prodMap Q.injective

theorem prod_coin (a : A ×ₒ B) (x : X ×ₒ Y) :
    (P.prod Q).Coin a x ↔ P.Coin a.1 x.1 ∧ Q.Coin a.2 x.2 := Prod.ext_iff

theorem pre_prod (U : X.Cut) (V : Y.Cut) :
    (P.prod Q).pre (U.prod V) = (P.pre U).prod (Q.pre V) := by
  ext a
  rw [mem_pre, Cut.mem_prod, mem_pre, mem_pre]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,e⟩
    exact ⟨⟨_,hx,((P.prod_coin Q a x).mp e).1⟩, ⟨_,hy,((P.prod_coin Q a x).mp e).2⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩,(P.prod_coin Q a _).mpr ⟨ex,ey⟩⟩

theorem prod_hi : (P.prod Q).hi = P.hi.prod Q.hi := by
  simp only [hi, ← pre_prod, Cut.prod_top_top]

theorem prod_lo : (P.prod Q).lo = P.lo.prod Q.lo := by
  ext a
  rw [mem_lo, prod_coin, Cut.mem_prod, mem_lo, mem_lo]
  rfl

theorem Desc.fst : (P.prod Q).Desc P (A.fst B) (X.fst Y) :=
  fun a x e => ((P.prod_coin Q a x).mp e).1

theorem Desc.snd : (P.prod Q).Desc Q (A.snd B) (X.snd Y) :=
  fun a x e => ((P.prod_coin Q a x).mp e).2

variable {P Q} {R : D.Pose Z} {f : A ⟶ₒ B} {g : X ⟶ₒ Y}

theorem Desc.prod {f' : A ⟶ₒ D} {g' : X ⟶ₒ Z}
    (d : P.Desc Q f g) (d' : P.Desc R f' g') :
    P.Desc (Q.prod R) (f.prod f') (g.prod g') :=
  fun _ _ e => (Q.prod_coin R _ _).mpr ⟨d e, d' e⟩

theorem Desc.prodMap {A' X' : C.Obj} {P' : A'.Pose X'}
    {f' : A' ⟶ₒ D} {g' : X' ⟶ₒ Z} (d : P.Desc Q f g) (d' : P'.Desc R f' g') :
    (P.prod P').Desc (Q.prod R) (f.prodMap f') (g.prodMap g') :=
  (d.comp (Desc.fst P P')).prod (d'.comp (Desc.snd P P'))

theorem Desc.inl (P : A.Pose X) (Q : B.Pose Y) :
    P.Desc (P.prod Q) (A.inl B) (X.inl Y) :=
  (Desc.id P).prod (Desc.zero ..)

theorem Desc.inr (P : A.Pose X) (Q : B.Pose Y) :
    Q.Desc (P.prod Q) (A.inr B) (X.inr Y) :=
  (Desc.zero ..).prod (Desc.id Q)

theorem Desc.injective_iff (d : P.Desc Q f g) :
    Function.Injective g ↔ P.hi ⊓ f.comap Q.lo = P.lo := by
  rw [← Hom.ker_eq_bot, ← P.pre_injective.eq_iff, d.pre_ker, pre_bot]

theorem Desc.surjective_iff (d : P.Desc Q f g) :
    Function.Surjective g ↔ Q.lo ⊔ f.map P.hi = Q.hi := by
  rw [← Hom.range_eq_top, ← Q.pre_injective.eq_iff, d.pre_range, pre_top]

theorem Desc.surjective (d : P.Desc Q f g) (h : f.map P.hi = Q.hi) :
    Function.Surjective g := by
  rw [d.surjective_iff, h, sup_eq_right.mpr Q.le]

theorem Desc.bijective (d : P.Desc Q f g) (h : Function.Injective f)
    (h₁ : f.map P.lo = Q.lo) (h₂ : f.map P.hi = Q.hi) :
    Function.Bijective g := by
  refine ⟨?_, d.surjective h₂⟩
  rw [d.injective_iff, ← h₁, Hom.comap_map_of_injective h, inf_eq_right.mpr P.le]

end Pose
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
