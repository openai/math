module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HFormat
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable {P Q I J K : Type}

namespace Format

variable {F : Format P I} {G : Format P J}

theorem morph_id (F : Format P I) : F.Morph F id :=
  fun _ _ _ => id

theorem Morph.comp {H : Format P K} {g f} (hg : G.Morph H g) (hf : F.Morph G f) :
    F.Morph H (fun i => g (f i)) :=
  fun _ _ _ e => hg (hf e)

theorem morph_const (j : J) : F.Morph G (fun _ => j) :=
  fun _ _ _ _ => G.refl ..

theorem Morph.prod {H : Format P K} {f g}
    (hf : F.Morph G f) (hg : F.Morph H g) :
    F.Morph (G.prod H) (fun i => (f i, g i)) :=
  fun _ _ _ e => ⟨hf e,hg e⟩

theorem Local.morph_leg {f : I → K} {p} (hf : F.Local p f) :
    F.Morph (leg p K) f := by
  rintro _ _ _ e rfl
  exact hf e

/-- Rectangular subset of a format. -/
def Rect (F : Format P I) (s : Set I) : Prop :=
  ∀ t, ∀ ⦃i j⦄, i ∈ s → j ∈ s → F.mix t i j ∈ s

theorem rect_univ (F : Format P I) : F.Rect Set.univ :=
  fun _ _ _ _ _ => True.intro

theorem rect_singleton (F : Format P I) (i : I) : F.Rect {i} := by
  rintro t x y (hx : x = i) (hy : y = i)
  simp [hx,hy]

theorem Rect.inter {s t} (hs : F.Rect s) (ht : F.Rect t) : F.Rect (s ∩ t) :=
  fun u _ _ a b => ⟨hs u a.1 b.1,ht u a.2 b.2⟩

theorem Rect.preimage {s} (hs : G.Rect s) {f} (hf : F.Morph G f) :
    F.Rect (f ⁻¹' s) := by
  intro t i j a b
  simpa [hf.mix] using hs t a b

theorem Rect.image {s} (hs : F.Rect s) {f} (hf : F.Morph G f) :
    G.Rect (f '' s) := by
  rintro t _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  exact ⟨_,hs t hi hj,hf.mix ..⟩

theorem Rect.map {s} (hs : F.Rect s) (f : P → Q) : (F.map f).Rect s := by
  intro t i j a b
  rw [map_mix]
  exact hs _ a b

theorem Rect.sep [CommMonoidWithZero K] {s} (hs : F.Rect s) :
    F.Sep (s.indicator fun _ => (1:K)) := by
  classical
  intro t i j
  simp only [Set.indicator, ite_mul, one_mul, zero_mul, ←ite_and]
  congr 1
  apply propext
  refine ⟨fun h => ?_, fun h => ⟨hs _ h.1 h.2,hs _ h.2 h.1⟩⟩
  exact ⟨by simpa using hs t h.1 h.2, by simpa using hs t h.2 h.1⟩

/-- Format on a rectangular subset. -/
def sub (F : Format P I) {s} (hs : F.Rect s) : Format P s where
  agrees p i j := F.agrees p i j
  equivalence _ := ⟨fun _ => F.refl ..,fun h => F.symm h,fun h g => F.trans h g⟩
  sep h := Subtype.ext (F.sep h)
  exists_mix t i j :=
    ⟨⟨_,hs t i.2 j.2⟩,fun _ h => F.mix_in h,fun _ h => F.mix_out h⟩
  finite i j := F.finite i j

@[simp] theorem sub_agrees {s} {hs : F.Rect s} (p i j) :
    (F.sub hs).agrees p i j ↔ F.agrees p i j := Iff.rfl

theorem morph_sub {s} (hs : F.Rect s) : (F.sub hs).Morph F Subtype.val :=
  fun _ _ _ => id

/-- Rectangular hull -/
def hull (F : Format P I) (s : Set I) : Set I :=
  {i | s.Nonempty ∧ ∀ p, ∃ j ∈ s, F.agrees p i j}

theorem subset_hull (F : Format P I) (s) : s ⊆ F.hull s :=
  fun _ h => ⟨⟨_,h⟩,fun _ => ⟨_,h,F.refl ..⟩⟩

theorem rect_hull (F : Format P I) (s) : F.Rect (F.hull s) := by
  intro t i j a b
  refine ⟨a.1,fun p => ?_⟩
  by_cases hp : p ∈ t
  · obtain ⟨k,hk,h⟩ := a.2 p
    exact ⟨k,hk,F.trans (F.mix_in hp) h⟩
  · obtain ⟨k,hk,h⟩ := b.2 p
    exact ⟨k,hk,F.trans (F.mix_out hp) h⟩

theorem surject_all (F : Format P I) (g : (p : P) → F.Class p)
    (h : ∃ i, {p | F.coord p i ≠ g p}.Finite) :
    ∃ i, ∀ p, F.coord p i = g p := by
  obtain ⟨i,h⟩ := h
  have : Nonempty I := ⟨i⟩
  obtain ⟨j,hj⟩ := F.surject h (fun p => g p)
  refine ⟨F.mix {p | F.coord p i ≠ g p} j i, fun p => ?_⟩
  by_cases hp : F.coord p i = g p
  · exact ((F.coord_local p) (F.mix_out (not_not.mpr hp))).trans hp
  · exact ((F.coord_local p) (F.mix_in hp)).trans (congrFun hj ⟨p,hp⟩)

theorem Rect.hull_subset {t} (ht : F.Rect t) {s} (h : s ⊆ t) :
    F.hull s ⊆ t := by
  rintro i ⟨⟨a,ha⟩,g⟩
  choose j hj hg using g
  obtain ⟨b,hb⟩ := (F.sub ht).surject_all (fun p => (F.sub ht).coord p ⟨_,h (hj p)⟩)
    ⟨⟨_,h ha⟩,(F.finite a i).subset fun p hp e =>
      hp ((F.sub ht).coord_eq.mpr (F.trans e (hg p)))⟩
  have : (b:I) = i := F.sep fun p => F.trans ((F.sub ht).coord_eq.mp (hb p)) (F.symm (hg p))
  exact this ▸ b.2

theorem finite_hull (F : Format P I) {s : Set I} (hs : s.Finite) :
    (F.hull s).Finite := by
  have := hs.to_subtype
  let t := ⋃ i : s, ⋃ j : s, {p | ¬F.agrees p i j}
  have : Finite t := (Set.finite_iUnion fun (i : s) =>
    Set.finite_iUnion fun (j : s) => F.finite i j).to_subtype
  choose w hw hw' using fun i : F.hull s => i.2.2
  let f (i : F.hull s) (p : t) : s := ⟨w i p,hw i p⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
  intro i j h
  refine Subtype.ext (F.sep fun p => F.trans (hw' i p) (F.trans ?_ (F.symm (hw' j p))))
  by_cases hp : p ∈ t
  · have : w i p = w j p := congrArg Subtype.val (congrFun h ⟨p,hp⟩)
    rw [this]
    exact F.refl ..
  · exact not_not.mp fun h => hp (Set.mem_iUnion.mpr ⟨⟨_,hw i p⟩,
      Set.mem_iUnion.mpr ⟨⟨_,hw j p⟩,h⟩⟩)

end Format

/-- A scored format. Score is the total score of the tuple.
`sep` says it varies as a sum of the individual coordinate scores. -/
@[ext]
structure Layout (P I : Type) where
  fmt : Format P I
  score : I → ℝ
  sep : fmt.ASep score

/-- A constant score -/
def Format.layout (F : Format P I) (c : ℝ := 0) : Layout P I :=
  ⟨F,fun _ => c,Format.ASep.const c⟩

@[simp] lemma Format.layout_fmt (F : Format P I) (c) : (F.layout c).fmt = F := rfl
@[simp] lemma Format.layout_score (F : Format P I) (c i) : (F.layout c).score i = c := rfl

namespace Layout

/-- Trivial layout -/
def tiny (P I : Type) [Subsingleton I] (c : ℝ := 0) : Layout P I :=
  (Format.tiny P I).layout c

@[simp] lemma tiny_fmt [Subsingleton I] (c) : (tiny P I c).fmt = Format.tiny P I := rfl
@[simp] lemma tiny_score [Subsingleton I] (c i) : (tiny P I c).score i = c := rfl

/-- Single leg -/
def leg (p : P) (w : I → ℝ) : Layout P I :=
  ⟨Format.leg p _,w,Format.Local.asep (p := p) (fun _ _ h => congrArg w (h rfl))⟩

@[simp] lemma leg_fmt (p : P) (w : I → ℝ) : (leg p w).fmt = Format.leg p I := rfl
@[simp] lemma leg_score (p : P) (w : I → ℝ) : (leg p w).score = w := rfl

section
variable (L : Layout P I) (M : Layout P J)

def prod : Layout P (I × J) :=
  ⟨L.fmt.prod M.fmt,fun x => L.score x.1 + M.score x.2,L.sep.fst.add M.sep.snd⟩

@[simp] lemma prod_fmt : (L.prod M).fmt = L.fmt.prod M.fmt := rfl
@[simp] lemma prod_score (x) : (L.prod M).score x = L.score x.1 + M.score x.2 := rfl

def map (f : P → Q) : Layout Q I :=
  ⟨L.fmt.map f,L.score,L.sep.map f⟩

@[simp] lemma map_fmt (f : P → Q) : (L.map f).fmt = L.fmt.map f := rfl
@[simp] lemma map_score (f : P → Q) : (L.map f).score = L.score := rfl

def scale (t : ℝ) : Layout P I :=
  ⟨L.fmt,fun x => t * L.score x,
    by intro s i j; rw [←mul_add,←mul_add,L.sep]⟩

@[simp] lemma scale_fmt (t) : (L.scale t).fmt = L.fmt := rfl
@[simp] lemma scale_score (t i) : (L.scale t).score i = t * L.score i := rfl

def shift (c : ℝ) : Layout P I :=
  ⟨L.fmt, fun x => L.score x + c, L.sep.add (Format.ASep.const _)⟩

@[simp] lemma shift_fmt (c) : (L.shift c).fmt = L.fmt := rfl
@[simp] lemma shift_score (c i) : (L.shift c).score i = L.score i + c := rfl

/-- Select along a pointwise map -/
def pull {F : Format P J} {f} (h : F.Morph L.fmt f) : Layout P J :=
  ⟨F,fun j => L.score (f j), L.sep.comp f h⟩

@[simp] lemma pull_fmt {F : Format P J} {f} (h : F.Morph L.fmt f) :
    (L.pull h).fmt = F := rfl
@[simp] lemma pull_score {F : Format P J} {f} (h : F.Morph L.fmt f) (j) :
    (L.pull h).score j = L.score (f j) := rfl

def sub {s} (hs : L.fmt.Rect s) : Layout P s :=
  L.pull (Format.morph_sub hs)

@[simp] lemma sub_fmt {s} (hs : L.fmt.Rect s) :
    (L.sub hs).fmt = L.fmt.sub hs := rfl
@[simp] lemma sub_score {s} (hs : L.fmt.Rect s) (i) :
    (L.sub hs).score i = L.score i := rfl

end

section
variable {A : Type} [Fintype A] {ι : A → Type}

def pi (L : ∀ a, Layout P (ι a)) : Layout P (∀ a, ι a) :=
  ⟨Format.pi (fun a => (L a).fmt), fun x => ∑ a, (L a).score (x a),
   Format.ASep.sum (fun a _ => (L a).sep.comp _ (Format.morph_apply a))⟩

@[simp] lemma pi_fmt (L : ∀ a, Layout P (ι a)) :
    (pi L).fmt = Format.pi (fun a => (L a).fmt) := rfl
@[simp] lemma pi_score (L : ∀ a, Layout P (ι a)) (x) :
    (pi L).score x = ∑ a, (L a).score (x a) := rfl

def legs (p : A → P) (w : ∀ a, ι a → ℝ) : Layout P (∀ a, ι a) :=
  pi (fun a => leg (p a) (w a))

@[simp] lemma legs_fmt (p : A → P) (w : ∀ a, ι a → ℝ) :
    (legs p w).fmt = Format.legs p := rfl
@[simp] lemma legs_score (p : A → P) (w : ∀ a, ι a → ℝ) (x) :
    (legs p w).score x = ∑ a, w a (x a) := rfl

end

@[simp] lemma map_id (L : Layout P I) : L.map id = L :=
  Layout.ext (by simp) rfl

@[simp] lemma map_map (L : Layout P I) {R : Type} (f : P → Q) (g : Q → R) :
    (L.map f).map g = L.map (fun p => g (f p)) :=
  Layout.ext (by simp) rfl

@[simp] lemma map_prod (L : Layout P I) (M : Layout P J) (f : P → Q) :
    (L.prod M).map f = (L.map f).prod (M.map f) :=
  Layout.ext (by simp) rfl

@[simp] lemma map_leg (p : P) (w : I → ℝ) (f : P → Q) :
    (leg p w).map f = leg (f p) w :=
  Layout.ext (by simp) rfl

@[simp] lemma map_pi {A : Type} [Fintype A] {ι : A → Type}
    (L : ∀ a, Layout P (ι a)) (f : P → Q) :
    (pi L).map f = pi (fun a => (L a).map f) :=
  Layout.ext (by simp) rfl

end Layout

/-- Point on a segment (use with 0 ≤ t ≤ 1). -/
def Step [Dist P] (t : ℝ) (x y z : P) : Prop :=
  dist x z = t * dist x y ∧ dist y z = (1 - t) * dist x y

lemma Step.refl [PseudoMetricSpace P] (t : ℝ) (x : P) : Step t x x x := by
  simp [Step]

/-- Universal moving color-space -/
structure Ride (P : Type) [Dist P] (t : ℝ) where
  x : P
  y : P
  z : P
  step : Step t x y z

namespace Layout

variable [PseudoMetricSpace P] {t : ℝ}

/-- Interpolating layouts. A common finer format is placed in three ways.
Scores for all three layouts have to separate on the finer format. -/
def Interp (t : ℝ) (L M N : Layout P I) : Prop :=
  (∃ H : Format (Ride P t) I,
    L.fmt = H.map Ride.x ∧ M.fmt = H.map Ride.y ∧ N.fmt = H.map Ride.z ∧
    H.ASep L.score ∧ H.ASep M.score ∧ H.ASep N.score) ∧
  ∀ i, N.score i = (1-t)*L.score i + t*M.score i

theorem interp_map {L M N : Layout Q I}
    (hm : M.fmt = L.fmt) (hn : N.fmt = L.fmt)
    {x y z : Q → P} (h : ∀ i, Step t (x i) (y i) (z i))
    (hs : ∀ i, N.score i = (1-t)*L.score i + t*M.score i) :
    Interp t (L.map x) (M.map y) (N.map z) := by
  let f (i : Q) : Ride P t := ⟨x i,y i,z i,h i⟩
  refine ⟨⟨L.fmt.map f, ?_,?_,?_,L.sep.map _, (hm ▸ M.sep).map _,(hn ▸ N.sep).map _⟩,hs⟩ <;>
    simp [hm,hn,f]

theorem Interp.refl (t : ℝ) (L : Layout P I) : Interp t L L L := by
  rw [← map_id L]
  exact interp_map rfl rfl (fun _ => Step.refl ..) (by simp [sub_mul])

theorem Interp.leg {x y z : P} (h : Step t x y z) {a b c : I → ℝ}
    (hs : ∀ i, c i = (1-t)*a i + t*b i) :
    Interp t (leg x a) (leg y b) (leg z c) := by
  have := interp_map (L := Layout.leg () a) (M := Layout.leg () b) (N := Layout.leg () c) rfl rfl
    (x := fun _ => x) (y := fun _ => y) (z := fun _ => z) (fun _ => h) hs
  simpa using this

theorem Interp.prod {L M N : Layout P I} {L' M' N' : Layout P J}
    (h : Interp t L M N) (g : Interp t L' M' N') :
    Interp t (L.prod L') (M.prod M') (N.prod N') := by
  obtain ⟨⟨H,h₁,h₂,h₃,h₄,h₅,h₆⟩,hs⟩ := h
  obtain ⟨⟨G,g₁,g₂,g₃,g₄,g₅,g₆⟩,gs⟩ := g
  refine ⟨⟨H.prod G,by simp [h₁,g₁],by simp [h₂,g₂],by simp [h₃,g₃],
    h₄.fst.add g₄.snd,h₅.fst.add g₅.snd,h₆.fst.add g₆.snd⟩,fun i => ?_⟩
  simp only [prod_score, hs, gs, mul_add]
  exact add_add_add_comm ..

theorem Interp.pi {A : Type} [Fintype A] {ι : A → Type} {L M N : ∀ a, Layout P (ι a)}
    (h : ∀ a, Interp t (L a) (M a) (N a)) :
    Interp t (pi L) (pi M) (pi N) := by
  choose H h₁ h₂ h₃ h₄ h₅ h₆ using fun a => (h a).1
  refine ⟨⟨Format.pi H,by simp [h₁],by simp [h₂],by simp [h₃],
    Format.ASep.sum (fun a _ => (h₄ a).comp _ (Format.morph_apply a)),
    Format.ASep.sum (fun a _ => (h₅ a).comp _ (Format.morph_apply a)),
    Format.ASep.sum (fun a _ => (h₆ a).comp _ (Format.morph_apply a))⟩,fun i => ?_⟩
  simp [fun a => (h a).2,Finset.mul_sum,Finset.sum_add_distrib]

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
