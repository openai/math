module

public import OAI.NumberTheory.BSD.C02.Mosaic.Shear

/-!
# Closure under projections, images and preimages

We reason via maximal charts: an incidence between shapes takes each
row into a single row, with distinct rows going into distinct rows.
Under this block decomposition of the projection the closure property
reduces to that on each individual row.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom Shape
variable {F : Frame} {x y : Shape F}

namespace Chart
variable {D : Chart y}

/-- An included array lies in a single row of the maximal chart. -/
theorem Maximal.factor (hd : D.Maximal) {I : Slots} {a : Atom F} (e : Inc (array I a) y) :
    ∃ i f, Inc.trans f (D.e i) = e := by
  let j : I := Classical.ofNonempty
  obtain ⟨i,k,h⟩ := D.cover.cover (e.idx j)
  let u : Move (D.atom i) (y (e.idx j)) := h ▸ (D.e i).mv k
  exact ⟨i, e.exists_factor _ (fun l => hd.slot i _ (u.trans ((e.mv j).symm.trans (e.mv l))))⟩

/-- Block decomposition through maximal charts. -/
theorem exists_factor {C : Chart x} (hc : C.Maximal) (hd : D.Maximal) (e : Inc x y) :
    ∃ (f : C.R ↪ D.R) (d : ∀ i, Inc (C.row i) (D.row (f i))),
      ∀ i, (C.e i).trans e = (d i).trans (D.e (f i)) := by
  choose f d h using (fun i => hd.factor ((C.e i).trans e))
  have inj (i j) (p : f i = f j) : i = j := by
    let u : Move (C.atom i) (D.atom (f i)) := (d i).mv Classical.ofNonempty
    let v : Move (C.atom i) (D.atom (f j)) := p ▸ u
    exact hc (v.trans ((d j).mv Classical.ofNonempty).symm)
  exact ⟨⟨f,fun _ _ => inj _ _⟩,d,fun i => (h i).symm⟩

end Chart

namespace Tiles

/-- Closure under slot projections, required only for homogeneous arrays. -/
class Projective (T : Tiles F) : Prop where
  project {a} {I J : Slots} (f : I ↪ J) (p : T.row a J) :
    ∃ q : T.row a I, ∀ s,
      s ∈ (T.code a).enc q ↔ ∃ t ∈ (T.code a).enc p, ∀ i, t (f i) = s i

variable (T : Tiles F) [T.Projective]

theorem project_row {a b} {I J : Slots} (e : Inc (array I a) (array J b))
    (p : T.row b J) :
    ∃ q : T.row a I, (T.code a).enc q = ((T.code b).enc p).map (T.A.run e.pr) := by
  obtain ⟨q,h⟩ := Projective.project e.idx p
  refine ⟨T.ctrl (fun i => (e.mv i).symm) q, ?_⟩
  ext s
  rw [T.code_ctrl, h]
  simp only [Assign.mv_symm,LinearEquiv.symm_symm]
  rw [Submodule.mem_map]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Assign.run_pr, LinearEquiv.symm_apply_eq]

private theorem extend {ι κ : Type} (f : ι ↪ κ) {X : κ → Type*}
    (s : ∀ j, Set (X j)) (ne : ∀ j, (s j).Nonempty)
    (t : ∀ i, X (f i)) (h : ∀ i, t i ∈ s (f i)) :
    ∃ u : ∀ j, X j, (∀ i, u (f i) = t i) ∧ ∀ j, u j ∈ s j := by
  have e (j : κ) : ∃ x ∈ s j, ∀ i (p : f i = j), p ▸ t i = x := by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨t i,h i,fun i' p => by cases f.injective p; rfl⟩
    · obtain ⟨x,hx⟩ := ne j
      exact ⟨x,hx,fun i p => (hj ⟨i,p⟩).elim⟩
  choose u hu he using e
  exact ⟨u,fun i => (he (f i) i rfl).symm,hu⟩

theorem project (e : Inc x y) (p : T.Pt y) :
    ∃ q : T.Pt x, T.enc q = (T.enc p).map (T.A.run e.pr) := by
  let C := Chart.base x
  let D := Chart.base y
  obtain ⟨f,d,h⟩ := Chart.exists_factor (C:=C) (D:=D)
    (Chart.base_maximal _) (Chart.base_maximal _) e
  obtain ⟨v,rfl⟩ := T.join_surjective (C:=D) (Chart.base_maximal _) p
  choose u hu using (fun i => T.project_row (d i) (v (f i)))
  have pr (i s) : T.A.run (C.e i).pr (T.A.run e.pr s) =
      T.A.run (d i).pr (T.A.run (D.e (f i)).pr s) := by
    rw [← Assign.run_seq, ← Inc.pr_trans, h, Inc.pr_trans, Assign.run_seq]
  refine ⟨T.join C u, ?_⟩
  ext t
  simp only [T.mem_join, hu, Submodule.mem_map]
  constructor
  · intro ht
    choose s hs he using ht
    obtain ⟨w,hw,hw'⟩ := extend f (X:=fun j => T.A.Space (D.row j)) (fun j => ↑((T.code _).enc (v j)))
      (fun j => ⟨0,Submodule.zero_mem _⟩) s hs
    refine ⟨(T.A.split D.cover).symm w,?_,T.A.space_ext C.cover (fun i => ?_)⟩
    · intro j
      rw [T.A.run_pr_split_symm D.cover w]
      exact hw' j
    · rw [pr, T.A.run_pr_split_symm D.cover w, hw, he]
  · rintro ⟨s,hs,rfl⟩ i
    exact ⟨_,hs (f i),(pr i s).symm⟩


/-! ## Positive primitive closure -/

variable [T.Bounds] [T.Mixing]

/-- Partial graph over a given subspace. -/
def graph (f : Hom x y) (p : T.Pt x) : T.Pt (x.sum y) :=
  T.shear f (T.pair p ⊥)

omit [T.Projective] in
theorem pair_graph (f : Hom x y) (p : T.Pt x) (s t) :
    T.A.pair s t ∈ T.enc (T.graph f p) ↔ s ∈ T.enc p ∧ T.A.run f s = t := by
  rw [graph,T.mem_shear,T.enc_pair,Assign.pair_mem_prod,T.enc_bot,Submodule.mem_bot,
    sub_eq_zero,eq_comm (a:=t)]

omit [T.Projective] in
theorem mem_graph (f : Hom x y) (p : T.Pt x) (w) :
    w ∈ T.enc (T.graph f p) ↔
    T.A.fst w ∈ T.enc p ∧ T.A.run f (T.A.fst w) = T.A.snd w := by
  rw [← T.A.pair_proj w,T.pair_graph,T.A.fst_pair,T.A.snd_pair]

def push (f : Hom x y) (p : T.Pt x) : T.Pt y :=
  (T.project (.inr x y) (T.graph f p)).choose

def pull (f : Hom x y) (q : T.Pt y) : T.Pt x :=
  (T.project (.inl x y) (T.graph f ⊤ ⊓ T.pair ⊤ q)).choose

theorem enc_push (f : Hom x y) (p : T.Pt x) :
    T.enc (T.push f p) = (T.enc p).map (T.A.run f) := by
  refine (T.project (.inr x y) _).choose_spec.trans ?_
  ext t
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨_, (T.mem_graph ..).mp h⟩
  · rintro ⟨s,h,rfl⟩
    exact ⟨_, (T.pair_graph ..).mpr ⟨h,rfl⟩, T.A.snd_pair ..⟩

theorem enc_pull (f : Hom x y) (q : T.Pt y) :
    T.enc (T.pull f q) = (T.enc q).comap (T.A.run f) := by
  refine (T.project (.inl x y) _).choose_spec.trans ?_
  rw [T.enc_inf,T.enc_pair,T.enc_top]
  ext s
  rw [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨w,⟨h,k⟩,rfl⟩
    change T.A.run f (T.A.fst w) ∈ _
    rw [((T.mem_graph ..).mp h).2]
    exact k.2
  · intro h
    exact ⟨T.A.pair s (T.A.run f s), ⟨by simp [pair_graph], by simpa⟩, T.A.fst_pair ..⟩

theorem gc (f : Hom x y) : GaloisConnection (T.push f) (T.pull f) := by
  intro p q
  rw [← T.enc_le,T.enc_push,← T.enc_le,T.enc_pull]
  exact Submodule.map_le_iff_le_comap

omit [T.Projective] in
theorem graph_injective (f : Hom x y) : Function.Injective (T.graph f) := by
  intro p q h
  apply T.enc_injective
  ext s
  have e (r : T.Pt x) : s ∈ T.enc r ↔ T.A.pair s (T.A.run f s) ∈ T.enc (T.graph f r) := by
    simp [pair_graph]
  rw [e p,e q,h]

theorem graph_inf (f : Hom x y) (p : T.Pt x) (q : T.Pt y) :
    T.graph f p ⊓ T.pair ⊤ q = T.graph f (p ⊓ T.pull f q) := by
  apply T.enc_injective
  ext w
  rw [T.enc_inf, Submodule.mem_inf, T.enc_pair,Assign.mem_prod,
    T.mem_graph,T.mem_graph,T.enc_inf,T.enc_pull,Submodule.mem_inf,
    Submodule.mem_comap,T.enc_top]
  constructor
  · rintro ⟨⟨a,e⟩,_,b⟩
    exact ⟨⟨a,by rwa [e]⟩,e⟩
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨⟨a,e⟩, trivial, by rwa [← e]⟩

theorem graph_pull (f : Hom x y) (q : T.Pt y) :
    T.graph f (T.pull f q) = T.graph f ⊤ ⊓ T.pair ⊤ q := by
  rw [T.graph_inf,top_inf_eq]

theorem push_le (f : Hom x y) (p : T.Pt x) (q : T.Pt y) :
    T.push f p ≤ q ↔ T.graph f p ≤ T.pair p q := by
  rw [← T.enc_le,T.enc_push,Submodule.map_le_iff_le_comap,← T.enc_le,T.enc_pair]
  constructor
  · intro h w hw
    obtain ⟨a,e⟩ := (T.mem_graph ..).mp hw
    rw [Assign.mem_prod,← e]
    exact ⟨a,h a⟩
  · intro h s hs
    exact ((T.A.pair_mem_prod ..).mp (h ((T.pair_graph ..).mpr ⟨hs,rfl⟩))).2

theorem graph_sup (f : Hom x y) (p : T.Pt x) :
    T.graph f p ⊔ T.pair ⊤ ⊥ = T.pair ⊤ (T.push f p) := by
  apply T.enc_injective
  rw [T.enc_sup,T.enc_pair,T.enc_pair,T.enc_push,T.enc_top,T.enc_bot]
  ext w
  rw [Submodule.mem_sup,T.A.mem_prod,Submodule.mem_map]
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    have e : T.A.snd t = 0 := ht.2
    rw [map_add T.A.snd,e,add_zero]
    exact ⟨trivial,_,(T.mem_graph ..).mp hs⟩
  · rintro ⟨_,s,hs,e⟩
    refine ⟨T.A.pair s (T.A.snd w), (T.pair_graph ..).mpr ⟨hs,e⟩,
      w - T.A.pair s (T.A.snd w), ?_, add_sub_cancel ..⟩
    simp [Assign.mem_prod]

open HeckeWeil.AR

variable [T.Volume] [T.MixVol] [T.Standard]

omit [T.Projective] in
@[simp] theorem len_graph (f : Hom x y) (p : T.Pt x) :
    len (T.graph f p) = len p := by
  rw [graph,T.len_shear,T.len_pair,T.len_bot,add_zero]

theorem len_push (f : Hom x y) (p : T.Pt x) :
    len (T.push f p) + len (p ⊓ T.pull f ⊥) = len p := by
  have h := len_val (T.graph f p) (T.pair ⊤ ⊥)
  rw [T.graph_inf,T.graph_sup,T.len_graph,T.len_graph,T.len_pair,T.len_pair,T.len_bot] at h
  linarith

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
