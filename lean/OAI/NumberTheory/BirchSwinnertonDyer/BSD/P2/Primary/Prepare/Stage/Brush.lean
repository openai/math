module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Stage

/-!
# Painting labels from geometric points

At each color in the star (the identity over the agenda level)
use the corresponding conjugate. Use the trivial paint away from
the star, convenient to include tests where the color ranges over
a general tint but the paint is constant since labels are defined
at the agenda level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

namespace Stage
variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}
variable {s : Stock A N} (D : Stage s)

def star := (Tint.single A.L 1).fiber D.F

lemma mem_star (c) : c ∈ D.star ↔ Level.restr D.le c = 1 :=
  Tint.mem_fiber_single D.le _ c

lemma res_star (g : GQ) : D.F.res g ∈ D.star ↔ A.L.res g = 1 := by
  rw [D.mem_star,Level.restr_res]

def hue (c : D.F.G) : GQ :=
  if c ∈ D.star then (D.F.surjective_res c).choose else 1

lemma restrict_hue {c} (hc : c ∈ D.star) : D.F.res (D.hue c) = c := by
  rw [hue,_root_.ite_eq_left hc]; exact (D.F.surjective_res c).choose_spec

lemma unity_hue (c) : A.L.res (D.hue c) = 1 := by
  by_cases hc : c ∈ D.star
  · rwa [← D.res_star,D.restrict_hue hc]
  · rw [hue,_root_.ite_eq_right hc,map_one]

/-- Totalize painting by arbitrary label if input not based. -/
def brush (i) (x : (p.P i).Point) : D.ink.Paint i := fun c ↦
  if h : (p.P i).Based x D.F then
    (⟨_,((A.full i).moves (A.table i) (D.unity_hue c) x).based h⟩ :
      Adapt.Label (p.P i) D.F)
  else Classical.ofNonempty

variable {i : ι} {x y : (p.P i).Point}

lemma val_brush (hx : (p.P i).Based x D.F) (c) :
    (D.brush i x c).val = (p.P i).swing (D.hue c) x := by
  rw [brush,_root_.dite_eq_left hx]

lemma moves_brush (hx : (p.P i).Based x D.F) (c) :
    (p.P i).Moves (D.hue c) x (D.brush i x c).val := by
  rw [D.val_brush hx]
  exact (A.full i).moves (A.table i) (D.unity_hue c) x

lemma inj_brush (hx : (p.P i).Based x D.F) (hy : (p.P i).Based y D.F) (c)
    (e : D.brush i x c = D.brush i y c) : x = y := by
  apply (A.full i).swing_inj (A.table i) (D.unity_hue c)
  rw [← D.val_brush hx, ← D.val_brush hy, e]

lemma base_brush (hx : (p.P i).Based x A.L) (c) :
    (D.brush i x c).val = x :=
  (D.moves_brush (hx.mono D.le) c).id (A.full i) hx (D.unity_hue c)

lemma moves_res (hx : (p.P i).Based x D.F) {g : GQ} (hg : A.L.res g = 1) :
    (p.P i).Moves g x (D.brush i x (D.F.res g)).val := by
  have a := (A.full i).moves (A.table i) hg x
  rwa [(D.moves_brush hx _).res a (A.full i) hx (D.restrict_hue ((D.res_star g).mpr hg))]

omit [LinearOrder ι] in
lemma good {E : Level} (le : A.L ≤ E) {t} (ht : t ∈ A.tints) : t.Good E := by
  cases t with
  | all => trivial
  | single K g => exact (show K ≤ A.L from A.good _ ht).trans le

lemma tint_mem {t} (ht : t ∈ A.tints) (c : D.F.G) :
    c ∈ t.fiber D.F ↔ Level.restr D.le c ∈ t.fiber A.L := by
  obtain ⟨g,rfl⟩ := D.F.surjective_res c
  rw [Level.restr_res,Tint.res_mem_fiber (good D.le ht),Tint.res_mem_fiber (A.good t ht)]

/-- Representation of a blob by a point tuple. -/
structure Dyed (a : Blob D.ink) (X : Tuple p) : Prop where
  tint : ∃ t ∈ A.tints, a.tint = t.fiber D.F
  based (i : ι) : (p.P i).Based (X i) D.F
  paint (i : ι) : a.paint i = D.brush i (X i)

namespace Dyed

variable {D} {a : Blob D.ink} {X : Tuple p}

lemma valid (h : D.Dyed a X) : (A.tag X).Valid D.F :=
  A.valid X D.le h.based

lemma settles (h : D.Dyed a X) : D.μ.loom.Settles (A.tag X) a := by
  intro g f e
  have eq := A.L.spark_res g f (e _ (A.spark_mem X))
  constructor
  · obtain ⟨t,ht,b⟩ := h.tint
    rw [b,D.tint_mem ht,D.tint_mem ht (D.F.res f),Level.restr_res,Level.restr_res,eq]
  intro _
  funext i
  change a.paint i _ = a.paint i _
  rw [h.paint i]
  apply Subtype.ext
  by_cases hg : A.L.res g = 1
  · exact (D.moves_res (h.based i) hg).of_stamp (D.moves_res (h.based i) (eq.symm.trans hg))
      (A.full i) (fun z hz ↦ e z (A.stamp_le X i hz))
  · have hf : A.L.res f ≠ 1 := ne_of_eq_of_ne eq.symm hg
    simp [D.val_brush (h.based i),hue,D.res_star,hg,hf]

lemma resolved (h : D.Dyed a X) {E} (ef : E ≤ D.F) (le : A.L ≤ E)
    (b : ∀ i, (p.P i).Based (X i) E) :
    D.μ.loom.Resolved ef a := by
  intro c d eq
  obtain ⟨g,rfl⟩ := D.F.surjective_res c
  obtain ⟨f,rfl⟩ := D.F.surjective_res d
  rw [Level.restr_res,Level.restr_res] at eq
  apply h.settles
  intro z hz
  let x : E := ⟨z,(A.valid X le b).1 z hz⟩
  change g x = f x
  rw [← E.coe_res, ← E.coe_res, eq]

lemma rate_eq (h : D.Dyed a X) (u i c) :
    A.rate u X i = Adapt.rate (a.paint i c).val (p.a i) (A.C i) u := by
  rw [h.paint,Agenda.rate, Adapt.rate, Adapt.rate,
    (D.moves_brush (h.based i) c).ht]

lemma wide (h : D.Dyed a X) : D.μ.loom.Costs a (A.rate 1 X) := by
  refine ⟨A.rate_nn zero_le_one X,fun c _ i ↦ ?_⟩
  rw [h.rate_eq _ i c]
  exact (D.μ.d i).costs_all ..

lemma sharp (h : D.Dyed a X) (hw : a.TinyBox p.W N) :
    D.μ.loom.Costs a (A.rate s.τ X) := by
  refine ⟨A.rate_nn s.τpos.le X,fun c _ i ↦ ?_⟩
  rw [h.rate_eq _ i c]
  refine (D.μ.d i).costs _ _ ⟨s.τpos,s.τle⟩ (.inl ?_)
  rw [← s.τsq]
  have := s.Npos
  exact one_div_le_one_div_of_le (by positivity) ((hw.steep i).trans (le_max_right ..))

end Dyed

def booth : Showcase D.ink where
  low i := (s.low i).image (D.brush i)
  high i := D.brush i (D.Y i)
  tests i := D.brush i '' A.tests i
  star := D.star
  tints := fun u ↦ ∃ t ∈ A.tints, u = t.fiber D.F
  zone := D.zone
  bandM := exp D.zone * p.W
  M i := exp D.zone * value p i (D.Y i)

lemma prep (ready :
    ∀ (w : World (p.scale D.F) D.F) {e : w.Display (p.coords D.F) p.W},
      w.Displays A.r A.k e → ∀ {g}, D.μ.loom.Thread A.r A.k w p.W e g →
        D.booth.Good g e p.W N (save ι A.k)) :
    A.Works N := by
  refine ⟨⟨D.F,D.S,D.μ,D.booth⟩,ready,D.le,fun i x hx ↦ ?_,fun t ht ↦ ⟨t,ht,rfl⟩⟩
  refine ⟨⟨x,(A.based i x hx).mono D.le⟩,rfl,x,hx,?_⟩
  exact funext fun c ↦ Subtype.ext (D.base_brush (A.based i x hx) c)

lemma tests (i) : (D.booth.tests i).Nonempty :=
  (A.tester i).to_set.image _

lemma all : univ ∈ D.booth.tints := by
  refine ⟨.all,A.all,?_⟩
  change univ = Tint.all.fiber D.F
  ext; simp

lemma frac : 1 / log N ≤ D.ink.frac D.booth.star :=
  s.star.trans (tint_frac (t := .single A.L 1) D.le).ge

lemma mem_low {l} : l ∈ D.booth.low i ↔ ∃ x ∈ s.low i, D.brush i x = l := mem_image

lemma low_based (hx : x ∈ s.low i) : (p.P i).Based x D.F :=
  D.based i x (.inl (s.low_page i hx))

lemma qty (i) : (D.booth.low i).card = (s.low i).card :=
  card_image_iff.mpr fun _ hx _ hy e ↦
    D.inj_brush (D.low_based hx) (D.low_based hy) 1 (congrFun e 1)

lemma inj_low (c i) : Set.InjOn (fun l ↦ l c) (D.booth.low i : Set (D.ink.Paint i)) := by
  intro l hl b hb e
  obtain ⟨x,hx,rfl⟩ := D.mem_low.mp hl
  obtain ⟨y,hy,rfl⟩ := D.mem_low.mp hb
  rw [D.inj_brush (D.low_based hx) (D.low_based hy) c e]

lemma high_low (c i) : ∀ l ∈ D.booth.low i, D.booth.high i c ≠ l c := by
  intro l hl e
  obtain ⟨x,hx,rfl⟩ := D.mem_low.mp hl
  exact (D.step i).fresh x (s.low_page i hx)
    (D.inj_brush (D.based i _ (.inr rfl)) (D.low_based hx) c e)

variable {a : Blob D.ink}

lemma low (h : D.booth.Low a) : ∃ X, D.Dyed a X ∧ ∀ j, X j ∈ s.low j := by
  choose X hx e using fun j ↦ D.mem_low.mp (h.labels j)
  exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.low_based (hx j), fun j ↦ (e j).symm⟩,hx⟩

lemma test (h : D.booth.Test a) : ∃ X, D.Dyed a X ∧ ∀ j, X j ∈ A.tests j := by
  choose X hx e using fun j ↦ show ∃ x ∈ A.tests j, _ from h.labels j
  exact ⟨X,⟨h.tint,fun j ↦ (A.based j _ (hx j)).mono D.le,fun j ↦ (e j).symm⟩,hx⟩

lemma old (h : D.booth.Old i a) : ∃ X, D.Dyed a X ∧ s.Pre i D.Y X := by
  have one j : ∃ x, (x ∈ s.page j ∨ j < i ∧ x = D.Y j) ∧ a.paint j = D.brush j x := by
    rcases h.labels j with l|⟨x,hx,e⟩|⟨lt,e⟩
    · obtain ⟨x,hx,e⟩ := D.mem_low.mp l
      exact ⟨x,.inl (s.low_page j hx),e.symm⟩
    · exact ⟨x,.inl (s.test_page j hx),e.symm⟩
    · exact ⟨_,.inr ⟨lt,rfl⟩,e⟩
  choose X hx e using one
  exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.based j _ ((hx j).imp_right And.right),e⟩,hx⟩

lemma new (h : D.booth.New i a) : ∃ X, D.Dyed a X ∧ s.Post i D.Y X := by
  have one j : ∃ x, (x ∈ s.low j ∨ j ≤ i ∧ x = D.Y j) ∧ a.paint j = D.brush j x := by
    rcases h.labels j with l|⟨le,e⟩
    · obtain ⟨x,hx,e⟩ := D.mem_low.mp l
      exact ⟨x,.inl hx,e.symm⟩
    · exact ⟨_,.inr ⟨le,rfl⟩,e⟩
  choose X hx e using one
  have u : s.Post i D.Y X := hx
  exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.based j _ (u.uses j),e⟩,u⟩

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
