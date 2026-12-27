module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Pilot

/-!
# Pushing an atlas along a composite
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

universe v' u' v'' u''
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable {F : C ⥤ D} [F.Additive] (G : D ⥤ E) [G.Additive]

namespace Tide
variable {T U : Tide V C} {q r : ℝ} {h : q ≤ r} {a : Pole V} {K : D}

/-! Iterated pushforward, landing in the direct push along the composite.
(This is not literally the same Tide as the twice pushed one, due to
normalization of band-arrow representatives.)
-/

lemma push_iter_alpha (ha : (T.X q).High a) (hb : (T.X r).High a) :
    (T.push (F ⋙ G)).alpha h ha hb = G.map ((T.push F).alpha h ha hb) := by
  rw [push_alpha, push_alpha]; rfl

lemma push_iter_alphaBand (w : V) (k l) :
    (T.push (F ⋙ G)).alphaBand h w k l = G.map ((T.push F).alphaBand h w k l) := by
  rw [push_alphaBand,push_alphaBand]; rfl

lemma Regular.iter (rX : (T.push F).Regular) : (T.push (F ⋙ G)).Regular := by
  intro q r h w k l
  have := rX h w k l
  rw [push_iter_alphaBand]
  exact inferInstanceAs (IsIso (G.map ((T.push F).alphaBand h w k l)))

variable {L : D}
@[instance_reducible]
def Form.iter (R : (T.push F).Form K) : (T.push (F ⋙ G)).Form (G.obj K) where
  atE t _ ha := G.map (R.atE t ha)
  inc_atE t _ _ ha g := (G.map_comp _ _).symm.trans (congrArg G.map (R.inc_atE t ha g))
  alpha_atE h ha hb := by
    rw [push_iter_alpha]; exact (G.map_comp _ _).symm.trans (congrArg G.map (R.alpha_atE h ha hb))

@[simp]
theorem Form.iter_atE (R : (T.push F).Form K) (t) {a} (ha : (T.X t).High a) :
    (R.iter G).atE t ha = G.map (R.atE t ha) := rfl

theorem Form.iter_post (R : (T.push F).Form K) (g : K ⟶ L) :
    (R.post g).iter G = (R.iter G).post (G.map g) := by ext; exact G.map_comp ..


theorem Form.iter_pre (R : (U.push F).Form K) (f : T ⟶ U) :
    (R.pre (f.push F)).iter G = (R.iter G).pre (f.push (F ⋙ G)) := by
  ext t a ha
  obtain ⟨b,hb,hf,_⟩ := (f.app t).both_high (f.app t) a
  rw [← (R.iter G).onE_atE _ t ha hb
    (show ((f.push (F ⋙ G)).app t).Allows a b from hf.push (F ⋙ G) _ _), f.push_onE _ t ha hb hf,
    iter_atE, ← R.onE_atE _ t ha hb (show ((f.push F).app t).Allows a b from hf.push F _ _),
    f.push_onE F t ha hb hf]
  exact G.map_comp ..


namespace Step

@[instance_reducible]
def iter (S : (T.push F).Step h) : (T.push (F ⋙ G)).Step h where
  K := G.obj S.K
  read := S.read.iter G
  splits ha hb := by
    rw [push_iter_alpha]
    exact ⟨(S.splits ha hb).some.map G⟩

@[simp] theorem iter_K (S : (T.push F).Step h) : (S.iter G).K = G.obj S.K := rfl
@[simp] theorem iter_read (S : (T.push F).Step h) : (S.iter G).read = S.read.iter G := rfl

namespace Respects
variable {S : (T.push F).Step h} {R : (U.push F).Step h} {f : T ⟶ U} (hf : S.Respects R (f.push F))

include hf
theorem iter : (S.iter G).Respects (R.iter G) (f.push (F ⋙ G)) :=
  ⟨G.map hf.map, by rw [iter_read, iter_read, ← Form.iter_post, hf.read_map, Form.iter_pre]⟩

theorem iter_map : (hf.iter G).map = G.map hf.map :=
  (S.iter G).ext (by rw [(hf.iter G).read_map, iter_read, iter_read, ← Form.iter_post,
    hf.read_map, Form.iter_pre])

end Respects
end Step


namespace Atlas
variable (A : (T.push F).Atlas)

@[instance_reducible]
def iter : (T.push (F ⋙ G)).Atlas where
  step h := (A.step h).iter G
  nested h h' hq hr := ⟨G.map (A.proj h h' hq hr), fun t _ ha =>
    (G.map_comp _ _).symm.trans (congrArg G.map (A.read_proj h h' hq hr t ha))⟩

@[simp] theorem iter_step (h : q ≤ r) : (A.iter G).step h = (A.step h).iter G := rfl
@[simp] theorem iter_K (h : q ≤ r) : (A.iter G).K h = G.obj (A.K h) := rfl
@[simp] theorem iter_read (h : q ≤ r) : (A.iter G).read h = (A.read h).iter G := rfl

@[simp]
theorem iter_proj {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    (A.iter G).proj h h' hq hr = G.map (A.proj h h' hq hr) :=
  ((A.iter G).step h).ext (by
    change ((A.iter G).read h).post _ = ((A.iter G).read h).post _
    rw [post_proj, iter_read, iter_read, ← Form.iter_post, post_proj])

@[simp]
theorem iter_inject {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    (A.iter G).inject h h' hq hr = G.map (A.inject h h' hq hr) :=
  (A.iter G).proj_ext₃ h h' hq hr
    (by rw [inject_left, iter_proj, ← G.map_comp, inject_left, G.map_zero])
    (by rw [inject_proj, iter_proj, ← G.map_comp, inject_proj, G.map_id]; rfl)
    (by rw [inject_right, iter_proj, ← G.map_comp, inject_right, G.map_zero])

variable {A} {B : (U.push F).Atlas} {f : T ⟶ U}

theorem Respects.iter (hf : A.Respects B (f.push F)) :
    (A.iter G).Respects (B.iter G) (f.push (F ⋙ G)) :=
  fun h => (hf h).iter G

end Atlas

end Tide

namespace XTide.Pilot
variable {X : XTide v C} {P : Pack C} (p : X.Pilot P F)

@[instance_reducible]
def iter : X.Pilot P (F ⋙ G) where
  regular := Tide.Regular.iter G p.regular
  read h := Tide.Form.iter G (p.read h)
  lo h _ ha := (congrArg G.map (p.lo h ha)).trans (G.map_zero ..)
  eq h := congrArg G.map (p.eq h)
  nested h k hqs htr := by
    obtain ⟨f,e⟩ := p.nested h k hqs htr
    exact ⟨G.map f, (Tide.Form.iter_post ..).symm.trans (congrArg (Tide.Form.iter G) e)⟩

lemma iter_atlas : (p.iter G).atlas = Tide.Atlas.iter G p.atlas := rfl

end XTide.Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
