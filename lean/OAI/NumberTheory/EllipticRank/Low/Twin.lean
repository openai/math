module
public import OAI.NumberTheory.EllipticRank.Low.Portal

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

theorem apply_hom {s} {f g : X ⟶ₕ Y} (h : f = g) (p : X.El s) :
    f p = g p := by rw [h]

namespace Tune
variable (t)

def splitShot (X Y : C.Obj) : t.film (X ×ₕ Y) ⟶ₕ (t.film X ×ₕ t.film Y) :=
  (t.shot (Hom.fst X Y)).pair (t.shot (Hom.snd X Y))

def joinShot (X Y : C.Obj) : t.film X ×ₕ t.film Y ⟶ₕ t.film (X ×ₕ Y) :=
  (t.shot (Hom.inl X Y)).copair (t.shot (Hom.inr X Y))

theorem split_join (X Y : C.Obj) :
    (t.splitShot X Y).comp (t.joinShot X Y) = Hom.id _ := by
  ext; apply HX.Obj.El.ext <;> ext <;> simp [splitShot,joinShot]

theorem join_split (X Y : C.Obj) :
    (t.joinShot X Y).comp (t.splitShot X Y) = Hom.id _ := by
  ext <;> simp [splitShot,joinShot]

end Tune

namespace Portal

variable (a : Portal t X x) (b : Portal t Y y)

def prodView : (t.film (X ×ₕ Y)).El t.obs ≃+ (x ×ₕ y).El ⊤ where
  toFun p := (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p))
  invFun p := t.joinShot X Y ((a.view.symm p.fst).pair (b.view.symm p.snd))
  left_inv p := by
    simpa [Tune.splitShot] using apply_hom (t.join_split X Y) p
  right_inv p := by
    have h := apply_hom (t.split_join X Y)
      ((a.view.symm p.fst).pair (b.view.symm p.snd))
    simp [Tune.splitShot, HX.Obj.El.ext_iff] at h ⊢
    simp [h]
  map_add' := by intros; ext <;> simp

theorem prodView_apply (p) :
    a.prodView b p = (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)) := rfl

theorem prodView_inr (p) :
    a.prodView b (t.shot (Hom.inr X Y) p) = Hom.inr x y (b.view p) := by
  have l : (Hom.fst X Y).comp (Hom.inr X Y) = 0 := by ext; simp
  have r : (Hom.snd X Y).comp (Hom.inr X Y) = Hom.id _ := by ext; simp
  rw [prodView_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp, l, r]
  simp

theorem dim_pair (U : (X ×ₕ Y).Sub) :
    U.dim = ((Hom.inr X Y).preimage U).dim + ((Hom.fst X Y).image U).dim := by
  have p : (Hom.inr X Y).preimage U = U.vert := by ext; simp
  have q : (Hom.fst X Y).image U = U.dom := by ext; simp [hx_mem, HX.Obj.El.exists_pair]
  rw [p,q,U.dim_vert_add_dom]

def prod : Portal t (X ×ₕ Y) (x ×ₕ y) where
  view := a.prodView b
  mass U u h := by
    rw [dim_pair U, dim_pair u]
    apply Tune.Span.add
    · apply b.mass
      intro p
      rw [← Tune.shot_preimage, Hom.mem_preimage, h, prodView_inr, Hom.mem_preimage]
    · apply a.mass
      intro p
      rw [← Tune.shot_image, Hom.mem_image, Hom.mem_image, (a.prodView b).surjective.exists]
      simp [h, prodView_apply]

theorem prod_view_apply (p) :
    (a.prod b).view p =
     (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)) := rfl

theorem fst : (a.prod b).Maps a (Hom.fst X Y) (Hom.fst x y) := by
  intro p; simp [prod_view_apply]

theorem snd : (a.prod b).Maps b (Hom.snd X Y) (Hom.snd x y) := by
  intro p; simp [prod_view_apply]

end Portal

namespace Portal

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem Maps.pair {H g} (h : a.Maps b F f) (k : a.Maps c H g) :
    a.Maps (b.prod c) (F.pair H) (f.pair g) := by
  have l : (Hom.fst Y Z).comp (F.pair H) = F := by ext; simp
  have r : (Hom.snd Y Z).comp (F.pair H) = H := by ext; simp
  intro p
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp, l, r, h, k]
  simp

theorem Maps.copair {H g} (h : a.Maps b F f) (k : c.Maps b H g) :
    (a.prod c).Maps b (F.copair H) (f.copair g) :=
  (h.comp (a.fst c)).add (k.comp (a.snd c))

theorem Maps.prod {W w} {d : Portal t W w} {H g} (h : a.Maps b F f) (k : c.Maps d H g) :
    (a.prod c).Maps (b.prod d) (F.prod H) (f.prod g) :=
  (h.comp (a.fst c)).pair (k.comp (a.snd c))

theorem Matches.prod (h : a.Matches U u) (k : b.Matches V v) :
    (a.prod b).Matches (U.prod V) (u.prod v) := by
  have e : U.prod V = (Hom.fst X Y).preimage U ⊓ (Hom.snd X Y).preimage V := by ext; simp
  have d : u.prod v = (Hom.fst x y).preimage u ⊓ (Hom.snd x y).preimage v := by ext; simp
  rw [e,d]
  exact ((a.fst b).preimage h).inf ((a.snd b).preimage k)

theorem Matches.sup (h : a.Matches U u) (k : a.Matches U' u') :
    a.Matches (U ⊔ U') (u ⊔ u') := by
  have e : U ⊔ U' = (Hom.fst X X + Hom.snd X X).image (U.prod U') := by
    ext; simp [hx_mem,HX.Obj.El.exists_pair, and_assoc, ← exists_and_left]
  have d : u ⊔ u' = (Hom.fst x x + Hom.snd x x).image (u.prod u') := by
    ext; simp [hx_mem,HX.Obj.El.exists_pair, and_assoc, ← exists_and_left]
  rw [e,d]
  exact ((a.fst a).add (a.snd a)).image (h.prod k)

theorem graph_range (F : X ⟶ₕ Y) :
    F.graph = ((Hom.id _).pair F).range := by ext; simp [hx_mem,HX.Obj.El.ext_iff]

theorem Maps.graph (h : a.Maps b F f) :
    (a.prod b).Matches F.graph f.graph := by
  rw [graph_range,graph_range]
  exact (a.id.pair h).range

theorem Matches.graph_pin {v : (x ×ₕ y).Sub} (h : (a.prod b).Matches F.graph v)
    (q : (x ×ₕ y).El ⊤) :
    q ∈ₕ v ↔ ∃ p, (a.view p).pair (b.view (t.shot F p)) = q := by
  obtain ⟨r,rfl⟩ := (a.prod b).view.surjective q
  rw [← h, graph_range, ← Tune.shot_range, Hom.mem_range]
  refine exists_congr fun p => ?_
  rw [← (a.prod b).view.injective.eq_iff]
  have s : (Hom.fst X Y).comp ((Hom.id X).pair F) = Hom.id _ := by ext; simp
  have t' : (Hom.snd X Y).comp ((Hom.id X).pair F) = F := by ext; simp
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp, s, ← Hom.comp_apply,
    ← Tune.shot_comp, t', Tune.shot_id, Hom.id_apply]

theorem Matches.is_graph {v : (x ×ₕ y).Sub} (h : (a.prod b).Matches F.graph v) :
    v.IsGraph ⊤ where
  total := by
    intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
    exact ⟨_, (h.graph_pin _).mpr ⟨p,rfl⟩⟩
  single := by
    intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
    simp [h.graph_pin]

theorem Matches.maps (h : (a.prod b).Matches F.graph f.graph) :
    a.Maps b F f := by
  intro p
  have m : (a.view p).pair (b.view (t.shot F p)) ∈ₕ f.graph :=
    (h.graph_pin _).mpr ⟨p,rfl⟩
  symm
  simpa using m

end Portal
