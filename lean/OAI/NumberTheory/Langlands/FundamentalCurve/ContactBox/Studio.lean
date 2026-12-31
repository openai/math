module
import OAI.NumberTheory.Langlands.RankHomGrid

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film.FilmMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.FillFrame

/-!
# Film studio: the cube and street
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Set TimeGroup

variable {ι I J N : Type} [Fintype I] [Fintype J] [Fintype N]
  {w : Shape I} {u : Shape J} {v : Shape N} {f : I ↪ N} {g : J ↪ N}
  {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]

namespace Shape.Split

omit [Fintype I] [Fintype J] [Fintype N] in
lemma sep (h : Shape.Split w u v f g) : Disjoint (range f) (range g) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨i,rfl⟩,j,e⟩
  exact Sum.inl_ne_inr (h.bij.1 (a₁ := Sum.inl i) (a₂ := Sum.inr j) e.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma vol (h : Shape.Split w u v f g) : v.vol = w.vol * u.vol := by
  rw [Shape.vol, ← Function.Bijective.prod_comp h.bij, Fintype.prod_sum_type]
  simp [h.left,h.right,Shape.vol]

end Shape.Split

variable (K I) in
def bare : Tray K I where
  C := Empty
  D := Empty
  v := ⟨Empty.elim, fun i => i.elim⟩
  deck := ⟨Empty.elim, Empty.elim, .refl _, Empty.elim, Empty.elim⟩
  well := ⟨fun i => i.elim, fun i => i.elim⟩

def bareRoute (T : Tray K N) (f : I ↪ N) : (bare I K).Route T f 1 :=
  ⟨⟨Empty.elim, fun {x} => Empty.elim x⟩, fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x,
    fun _ _ ⟨x,_⟩ => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩

namespace Engine

variable [HasRoll] {S : Site K} (E : Engine S) (U : UFrame ι) [U.CI]
  {T : ι → Tray K I} {V : ι → Tray K J} {W : ι → Tray K N}

/-- Canonical film for any tray sequence. -/
def film (T : ι → Tray K I) (w : Shape I) : Film U (fun n => E.rack (T n) w) :=
  Film.get ..

def placeOne (r : ∀ n, (T n).Route (W n) f 1) (hw : ∀ i, v (f i) = w i) (n) :=
  E.place (w := w) (u := v) (r n) (fun _ => S.D.one_mem) (fun i => by simp [hw])

lemma axis_one (r : ∀ n, (T n).Route (W n) f 1) (hw : ∀ i, v (f i) = w i) (i t) :
    (E.film U T w).pad (E.film U W v) (E.placeOne r hw) ((E.film U T w).axis i t) =
      (E.film U W v).axis (f i) t := by
  rw [Film.pad_axis]
  simp

def pair (h : Shape.Split w u v f g)
    (r : ∀ n, (T n).Route (W n) f 1)
    (s : ∀ n, (V n).Route (W n) g 1)
    (hd : ∀ n, Disjoint (range (r n).g) (range (s n).g)) :
    IndepPair (E.film U T w).L (E.film U V u).L (E.film U W v).L where
  left := (E.film U T w).pad (E.film U W v) (E.placeOne r h.left)
  right := (E.film U V u).pad (E.film U W v) (E.placeOne s h.right)
  rk_inf x y := by
    have z := (E.film U T w).pad_product (E.film U W v) (E.placeOne r h.left)
      (E.film U V u) (E.placeOne s h.right) h.sep hd x y
    rw [div_mul_div_comm, ← h.vol] at z
    exact (div_left_inj' v.vol_pos.ne').mp z

private lemma bare_fill :
    (E.film U (fun _ => bare I K) w).frame.Fillable := by
  refine Frame.fillable (fun a => (E.film U (fun _ => bare _ K) a).frame) ?_
  intro I J N _ _ _ w u v f g h
  let r : ι → _ := fun _ => bareRoute (bare N K) f
  let s : ι → _ := fun _ => bareRoute (bare N K) g
  exact ⟨E.pair U h r s
    (fun _ => Set.disjoint_left.mpr fun _ ⟨x,_⟩ => Empty.elim x),
    E.axis_one U r h.left, E.axis_one U s h.right⟩

lemma fillable :
    (E.film U T w).frame.Fillable := by
  let X := E.film U (fun _ => bare I K) w
  let Y := E.film U T w
  obtain ⟨G,hG,hax⟩ : X.frame.Fillable := E.bare_fill U
  let r := fun n => bareRoute (T n) (.refl _)
  let hw : ∀ i, w (Function.Embedding.refl I i) = w i := fun _ => rfl
  let φ : RankHom X.frame.L Y.frame.L :=
    ⟨X.pad Y (E.placeOne r hw), 1, zero_le_one, fun x => by
      change rk (X.pad Y _ x) = 1 * rk (x : X.L)
      erw [X.rank_pad, div_self w.vol_pos.ne']
      rfl⟩
  refine ⟨φ.mapGrid G, ?_, fun i t => ?_⟩
  · rw [φ.law_mapGrid, show φ.scale = 1 from rfl, ENNReal.ofReal_one, one_smul]
    exact hG
  rw [φ.cut_mapGrid,hax]
  exact E.axis_one U r hw i t

/-- Coherent frames with erosions. -/
def street (T : ι → Tray K I) : Street I where
  b w := (E.film U T w).frame.fill (E.fillable U)
  lift {u w} D :=
    (E.film U T u).slice (E.film U T w) (fun n => E.erode (T n) D)
  fits {u w} _ := (E.film U T u).fits (E.film U T w) ..

def step (d : ∀ n, Option (T n).D) : (E.street U T).Action where
  act w := (E.film U T w).step d
  lifts {u w} D := (E.film U T u).lifts (E.film U T w) (fun n => E.erode (T n) D) d

lemma commute (d e : ∀ n, Option (T n).D) :
    Commute (E.step U d) (E.step U e) :=
  Street.Action.ext (funext fun w => ((E.film U T w).steps d e).eq)

def spare (c : ∀ n, (T n).C) (hc : ∀ n, c n ∉ range (T n).c)
    (i : I) (A : Light K) : (E.street U T).Mark where
  val w := (E.film U T w).spare c hc i A
  lift {u w} D hz := by
    have e : (E.street U T).lift D ⊥ = ⊥ := by
      rw [((E.street U T).fits D).bot,hz,Frame.axis_zero]
    erw [inf_comm, ← bot_sup_eq (_ ⊓ _), ← e]
    exact (E.film U T u).slice_spare (E.film U T w) ..

section Cube

attribute [local instance 10] Ranked.metricSpace

variable {a : I → TimeGroup K} {r : ∀ n, (T n).Route (W n) f a}
  (p : ∀ n, (E.rack (T n) w).Placement (E.rack (W n) v) (r n))

lemma pad_cube {s} (hs : UpperEvent s) :
    (E.film U T w).pad (E.film U W v) p (((E.street U T).b w).cube.cut s) =
      ((E.street U W).b v).cube.cut
        ((fun x i => x (f i) / scale (a i)) ⁻¹' s) := by
  refine Brick.map_cube ((E.street U T).b w) ((E.street U W).b v)
    ((E.film U T w).pad (E.film U W v) p) ?_ _ ?_ ?_ ?_ hs
  · exact continuous_gap_map _ ((E.film U T w).gap_pad (E.film U W v) p)
  · fun_prop
  · exact fun _ _ h i => div_le_div_of_nonneg_right (h _) (scale_pos _).le
  intro i t
  have e : (fun x i => x (f i) / scale (a i)) ⁻¹' ray i t =
      ray (f i) (scale (a i)*t) :=
    Set.ext fun x => (le_div_iff₀' (scale_pos (a i))).trans (by rw [mul_neg]; rfl)
  rw [e,Brick.cut]
  exact (E.film U T w).pad_axis (E.film U W v) p ..

end Cube

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
