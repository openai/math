module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Lift.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rate

/-! Cold Hub and sparse decks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

namespace Snow
open Fan Mat
open scoped ENNReal

variable {a : Ambient} {K : Type} [Field K]
variable {A B C D : Slot}

/-- Auxiliary cold witness. -/
structure Court (a : Ambient) (K : Type) [Field K] where
  m : Hub ℕ K
  ultra : m.u = a.u
  τ : AlgebraicClosure ℚ →+* K
  descends i : (m.p i).pullCoeff τ = a.H

theorem get (a : Ambient) : ∃ (K : Type) (_ : Field K), Nonempty (Court a K) := by
  obtain ⟨K,inst,alg,l,hl,hit⟩ := exists_cold_extension (AlgebraicClosure ℚ)
  obtain ⟨G,g,e⟩ := a.triv.extend l (fun x => (hl x).trans (by rw [a.triv]))
  let τ := algebraMap (AlgebraicClosure ℚ) K
  refine ⟨K,inst,⟨{
    m := {
      u := a.u
      p _ := G
      issue _ r := (hit r).choose
      log_issue _ r := by rw [g]; exact (hit r).choose_spec
      real_dist _ := ?_
      large _ := ?_ }
    ultra := rfl
    τ := τ
    descends _ := e
  }⟩⟩
  · intro p q; rw [← a.realizes,← e]
    simp
  · obtain ⟨s,i,j⟩ := TF.large_of_triv a.triv
    rw [← e] at i j
    refine ⟨τ ∘ s,i,?_⟩
    simpa [← map_sub] using j

section

variable {m : Hub ℕ K}

def Shows (R : Deck Base B) (x : Mat A B K) (p : Plane m A) : Prop :=
  ∃ (C : Slot) (F : Col m C) (f : ∀ i, B i → C i),
    R.Inlay F.deck f ∧ p = Plane.span F (x ◆ (graph K f).tr)

variable {R : Deck Base B} {x : Mat A B K} {p : Plane m A}

theorem Shows.shift (h : Shows R x p) (c) :
    Shows R (m.cash c • x) (p.shift c) := by
  obtain ⟨C,F,f,g,rfl⟩ := h
  exact ⟨C,F,f,g,by rw [Plane.shift_span,smul_mm]⟩

theorem shows_base (m : Hub ℕ K) (A : Slot) :
    Shows (Deck.leg 0 A) 1 (Plane.base m A) := by
  refine ⟨_,m.here A,fun _ a => a,?_,?_⟩
  · intros i p a b; simp
  · simp [Plane.base]

theorem Shows.rate_eq (h : Shows R x p)
    {S : Deck Base C} {y : Mat A C K} {q : Plane m A} (k : Shows S y q)
    {s} (hs : 0 < s) (e n) :
    Row.rate e n s p q =
      m.w s (Row.tariff n s) R (S.atPos (pos e s)) (x.tr ◆ y) := by
  obtain ⟨_,F,f,hf,rfl⟩ := h
  obtain ⟨_,G,g,hg,rfl⟩ := k
  rw [rate_span hs,tr_mm,tr_tr,mm_assoc,← mm_assoc x.tr]
  unfold Market.w Deck.atPos
  rw [Deck.cost_inlay _ hf (hg.map _)]

end

@[instance_reducible] def deck {p : Place} (R : p.Sheet B) : Deck Base B where
  env := {
    atIdx i := (R.rack i).box.I
    finite _ := Fintype.ofFinite _
  }
  fmt i := (R.rack i).box.fmt
  code i := (R.rack i).code
  inj i := (R.rack i).code.injective

namespace Court

variable (c : Court a K) [Live B]

@[instance_reducible] def col (R : a.Sheet B) : Col c.m (deck R).env where
  deck := Deck.full (deck R).fmt
  inhabited_env i := ⟨(deck R).code i Classical.ofNonempty⟩
  plain := c.m.plain_full _
  near ε h := by
    rw [c.ultra]
    filter_upwards [R.near ε h] with i hi
    change (R.rack i).box.fmt.On _
    rw [Format.on_iff]
    intro p hp
    obtain ⟨y,hy,rfl⟩ := hi p (by simpa [Box.support])
    exact ⟨coord 0 0,by simp,by rwa [coord_distY,sub_zero]⟩

def piece (R : a.Sheet B) (x : Mat A B K) : Plane c.m A :=
  Plane.span (c.col R) (x ◆ (graph K (deck R).code).tr)

theorem shows_piece (R : a.Sheet B) (x : Mat A B K) :
    Shows (deck R) x (c.piece R x) :=
  ⟨_,_,_,(deck R).inlay_code,rfl⟩

theorem piece_add (R : a.Sheet B) (x y : Mat A B K) :
    c.piece R (x+y) ≤ c.piece R x ⊔ c.piece R y := by
  unfold piece
  rw [add_mm]
  exact Plane.span_add _ _ _

theorem piece_shift (R : a.Sheet B) (x : Mat A B K) (v) :
    c.piece R (c.m.cash v • x) = (c.piece R x).shift v := by
  rw [piece,piece,smul_mm,Plane.shift_span]

variable [Live C]

theorem piece_emb (R : a.Sheet B) (S : a.Sheet C) (x : Mat A B K)
    (f : ∀ i, B i → C i)
    (g : ∀ i, Box.Emb (R.rack i).box (S.rack i).box)
    (h : ∀ i b, (deck S).code i (f i b) = g i ((deck R).code i b)) :
    c.piece S (x ◆ (graph K f).tr) ≤ c.piece R x := by
  have hg : (c.col R).deck.Inlay (c.col S).deck (fun i => g i) :=
    fun i _ _ _ => (g i).agrees_iff
  refine Plane.le_of (Col.of_inlay hg).tr ?_
  rw [mm_assoc,mm_assoc,← tr_mm,← tr_mm,graph_comp,graph_comp]
  simp_rw [h]

theorem piece_cols (R : a.Sheet B) (S : a.Sheet C) (x : Mat A B K) (y : Mat A C K) :
    c.piece (R.sum S) (cols x y) ≤ c.piece R x ⊔ c.piece S y := by
  rw [cols_eq]
  let t i := (R.rack i).stack (S.rack i)
  refine (c.piece_add _ _ _).trans (sup_le_sup ?_ ?_)
  · exact c.piece_emb R (R.sum S) x (fun _ => Sum.inl) (fun i => (t i).left)
      (fun i => (t i).left_code)
  · exact c.piece_emb S (R.sum S) y (fun _ => Sum.inr) (fun i => (t i).right)
      (fun i => (t i).right_code)

end Court

@[instance_reducible] def rackAt (R : Deck Base A) (i) : Rack (A i) :=
  ⟨.of (R.fmt i), ⟨R.code i, R.inj i⟩⟩

theorem tensor_scene (R : Deck Base A) (S : Deck Base B) (x : Mat A B K) (i) :
    R.tensor S x i = (rackAt R i).scene (rackAt S i) (x i) := by
  let T := (rackAt R i).prod (rackAt S i)
  apply congrArg T.box.tensor
  funext z
  by_cases h : z ∈ Set.range T.code
  · obtain ⟨⟨a,b⟩,rfl⟩ := h
    exact (R.pad_apply S x i a b).trans (T.pack_code (fun z => x i z.1 z.2) (a,b)).symm
  · rw [T.pack_of_not _ h]
    obtain ⟨l,r⟩ := z
    by_contra g
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := R.pad_support S (a:=l) (b:=r) g
    exact h ⟨(a,b),rfl⟩

def east : Axis := ⟨coord 1 0,by rw [← dist_zero_right,← coord_zero,coord_distX];simp⟩

theorem east_pos (s) : pos east s = coord s 0 := by
  ext; simp [pos,east,coord,PiLp.single_apply]

theorem point_pos (s lam t) : point 0 lam t + pos east s = point s lam t := by
  ext; simp [point,east_pos,coord,add_comm,PiLp.single_apply]

theorem shifted {R : Deck Base A} {i} {F : Fan} {lam}
    (h : (rackAt R i).Broadcast (F.edge 0 lam)) (s) :
    (rackAt (R.atPos (pos east s)) i).Broadcast (F.edge s lam) := by
  refine ⟨F.edge_nonempty ..,?_,?_⟩
  · change (R.atPos _).On i _
    apply Deck.On.map (F:=R) (j:=i) h.on
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨_,ht,(point_pos ..).symm⟩
  · intro p hp x y g
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact h.sep _ (Finset.mem_image_of_mem _ ht) x y (g _ (point_pos ..))

end Snow
end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
