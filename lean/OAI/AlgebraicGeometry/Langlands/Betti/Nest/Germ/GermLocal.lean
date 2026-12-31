module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.MV

/-! # Locality of germ cochains -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ

open EtaleTheory Filter Topology Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
variable (G : Germ X) {s t : Set X}

@[instance_reducible]
def ident : G.Arrow G id where
  cont := continuous_id
  a := AddMonoidHom.id _
  mem _ _ := id

def restr (h : t ⊆ s) (n) : G.row s n →+ G.row t n :=
  G.ident.map (fun _ hx => h hx) n

lemma restr_π (h : t ⊆ s) (u) :
    G.restr h n (G.π s n u) = G.π t n u := rfl

lemma restr_surj (h : t ⊆ s) : Surjective (G.restr h n) := by
  intro u
  obtain ⟨_,rfl⟩ := G.surj t u
  exact ⟨_, (G.restr_π h _)⟩

lemma restr_restr {v} (k : v ⊆ t) (h : t ⊆ s) (u) :
    G.restr k n (G.restr h n u) = G.restr (k.trans h) n u := by
  obtain ⟨_,rfl⟩ := G.surj s u
  rfl

lemma restr_self (u : G.row s n) : G.restr (subset_refl s) n u = u := by
  obtain ⟨_,rfl⟩ := G.surj s u
  rfl

lemma restr_alt (h : t ⊆ s) (u) :
    G.restr h (n+1) ((G.co s).alt n u) = (G.co t).alt n (G.restr h n u) :=
  (CoAb.alt_naturality (G.co s) (G.co t) (G.restr h) (G.ident.natural (fun _ hx => h hx)) ..).symm

abbrev cx (s) := (G.co s).cx

@[instance_reducible]
def res (h : t ⊆ s) : (G.cx s).Hom (G.cx t) where
  f n := G.restr h (n+1)
  comm _ _ := (G.restr_alt ..).symm

def spot {x} (hx : x ∈ s) (n) : G.row s n →+ G.row {x} n :=
  G.restr (Set.singleton_subset_iff.mpr hx) n

lemma spot_π {x} (hx : x ∈ s) (u) :
    G.spot hx n (G.π s n u) = G.π {x} n u := rfl

lemma zero_pt {x : X} (u) :
    G.π {x} n u = 0 ↔ Near x (fun t y => u t ∈ G.ker y) := by simp [zero]

lemma spot_ext {u v : G.row s n}
    (h : ∀ x, ∀ hx : x ∈ s, G.spot hx n u = G.spot hx n v) : u = v := by
  rw [← sub_eq_zero]
  replace h x hx : G.spot (s := s) (x := x) hx n (u-v) = 0 := by rw [map_sub,h,sub_self]
  generalize u-v = w at *
  obtain ⟨_,rfl⟩ := G.surj s w
  simp only [spot_π,zero_pt] at h
  exact (G.zero ..).mpr h

instance sub_empty (n) : Subsingleton (G.row ∅ n) :=
  ⟨fun _ _ => G.spot_ext fun _ h => h.elim⟩

lemma shrink {x} {u v : G.row s n} (hs : s ∈ 𝓝 x)
    (e : G.spot (mem_of_mem_nhds hs) n u = G.spot (mem_of_mem_nhds hs) n v) :
    ∃ w, IsOpen w ∧ x ∈ w ∧ ∃ hw : w ⊆ s, G.restr hw n u = G.restr hw n v := by
  rw [← sub_eq_zero, ← map_sub] at e
  obtain ⟨z,hz⟩ := G.surj s (u - v)
  rw [← hz,spot_π,zero_pt] at e
  obtain ⟨w,hw,o,xw⟩ := mem_nhds_iff.mp (inter_mem hs (e.near fun _ => G.loose _))
  refine ⟨w,o,xw,(fun y h => (hw h).1),?_⟩
  erw [← sub_eq_zero, ← map_sub, ← hz,restr_π,zero]
  exact fun y h => (hw h).2

lemma shrink_exact {x} (hs : s ∈ 𝓝 x) (u) (hu : (G.co s).alt (n+1) u = 0) :
    ∃ v : G.row s n, ∃ w, IsOpen w ∧ x ∈ w ∧ ∃ hw : w ⊆ s,
      G.restr hw (n+1) ((G.co s).alt n v) = G.restr hw (n+1) u := by
  have hx := Set.singleton_subset_iff.mpr (mem_of_mem_nhds hs)
  have ex := (G.extra x).exact n (G.restr hx _ u) (by rw [← restr_alt,hu,map_zero])
  obtain ⟨v,hv⟩ := G.restr_surj hx ((G.extra x).h n (G.restr hx _ u))
  exact ⟨v, G.shrink hs (by rw [spot,restr_alt,hv,ex])⟩

/-- Peek at coordinate x as *first entry*. -/
def peek {x} (hx : x ∈ s) (n) : G.row s (n+1) →+ G.row {x} n :=
  (G.insert x n).comp (G.spot hx _)

lemma peek_π {x} (hx : x ∈ s) (u) :
    G.peek hx n (G.π s (n+1) u) = G.π {x} n (fun t => u (Fin.cons x t)) := rfl

lemma peek_cst {x} (hx : x ∈ s) (a) :
    G.peek hx n (G.cst s (n+1) a) = G.cst {x} n a := rfl

lemma peek_restr {x} (hx : x ∈ t) (h : t ⊆ s) (u) :
    G.peek hx n (G.restr h (n+1) u) = G.peek (h hx) n u := by
  obtain ⟨_,rfl⟩ := G.surj s u; rfl

lemma peek_ext (o : IsOpen s) {u v : G.row s (n+1)}
    (h : ∀ x, ∀ hx : x ∈ s, G.peek hx n u = G.peek hx n v) : u = v := by
  obtain ⟨w,e⟩ := G.surj s (u-v)
  rw [← sub_eq_zero,← e,zero]
  intro x hx
  refine Near.cons.mpr ((eventually_mem_set.mpr (o.mem_nhds hx)).mono ?_)
  intro y hy
  apply (G.zero_pt _).mp
  rw [← peek_π G hy, e, map_sub, h, sub_self]

lemma peek_surj (v : ∀ x ∈ s, G.row {x} n) :
    ∃ u, ∀ x, ∀ hx : x ∈ s, G.peek hx n u = v x hx := by
  classical
  let a x := if h : x ∈ s then v x h else 0
  choose w hw using fun x => G.surj {x} (a x)
  refine ⟨G.π _ _ (fun t => w (t 0) (Fin.tail t)), fun x hx => ?_⟩
  rw [peek_π]
  simp only [Fin.cons_zero, Fin.tail_cons, hw, a, dite_eq_left hx]

lemma peek_bijective :
    Bijective (fun u x => G.peek (Set.mem_univ x) n u) := by
  refine ⟨fun _ _ e => G.peek_ext isOpen_univ fun x _ => congrFun e x, fun v => ?_⟩
  obtain ⟨u,h⟩ := G.peek_surj (s := Set.univ) fun x _ => v x
  exact ⟨u,funext fun x => h x trivial⟩

section Map
variable {G} {H : Germ Y} {f : Y → X} (g : G.Arrow H f)
variable {r : Set Y} (h : Set.MapsTo f r s)

def Arrow.at (y : Y) (n) : G.row {f y} n →+ H.row {y} n :=
  g.map (by simp) n

lemma Arrow.peek_map {y} (hy : y ∈ r) (u) :
    H.peek hy n (g.map h (n+1) u) = g.at y n (G.peek (h hy) n u) := by
  obtain ⟨_,rfl⟩ := G.surj s u
  rw [map_π,peek_π,peek_π, Arrow.at,map_π]
  simp only [Near.map_cons]

end Map

lemma mv (os : IsOpen s) (ot : IsOpen t) :
    Cx.MV (G.res (Set.subset_union_left (s := s) (t := t))) (G.res Set.subset_union_right)
      (G.res Set.inter_subset_left) (G.res Set.inter_subset_right) := by
  classical
  have a : s ⊆ s ∪ t := Set.subset_union_left
  have b : t ⊆ s ∪ t := Set.subset_union_right
  have c : s ∩ t ⊆ s := Set.inter_subset_left
  have d : s ∩ t ⊆ t := Set.inter_subset_right
  intro n
  constructor
  · intro u v h
    apply G.peek_ext (os.union ot)
    rintro x (hx|hx)
    · have e : G.restr a _ u = G.restr a _ v := congrArg Prod.fst h
      rw [← peek_restr _ hx a, ← peek_restr _ hx a,e]
    · have e : G.restr b _ u = G.restr b _ v := congrArg Prod.snd h
      rw [← peek_restr _ hx b, ← peek_restr _ hx b,e]
  · rintro ⟨u,v⟩
    change G.restr c _ u - G.restr d _ v = 0 ↔ ∃ w, (G.restr a _ w,G.restr b _ w) = (u,v)
    simp only [sub_eq_zero,Prod.mk.injEq]
    constructor
    · intro e
      obtain ⟨w,hw⟩ := G.peek_surj (s := s ∪ t) (fun x h =>
        if k : x ∈ s then G.peek k n u else G.peek (Or.resolve_left h k) n v)
      refine ⟨w,G.peek_ext os (fun x h => ?_),G.peek_ext ot (fun x h => ?_)⟩
      · rw [peek_restr,hw,dite_eq_left h]
      · rw [peek_restr,hw]
        split
        · rename_i k
          rw [← peek_restr _ (show x ∈ s ∩ t from ⟨k,h⟩) c,e,peek_restr]
        · rfl
    · rintro ⟨w,rfl,rfl⟩
      rw [restr_restr,restr_restr]
  · intro v
    obtain ⟨u,e⟩ := G.restr_surj c v
    exact ⟨(u,0), show G.restr c _ u - G.restr d _ 0 = v by rw [e,map_zero,sub_zero]⟩

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ
