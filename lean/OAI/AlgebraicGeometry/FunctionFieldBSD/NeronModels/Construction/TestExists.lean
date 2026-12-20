module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.TestPoint
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Weak
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Diagonal
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Derivative
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Spread

/-!
# Regularity test points

Each quasiprojective weak smooth model admits, per place, a point witnessing
fiberwise regularity of every translation family.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT

variable {B : Base} {A : AGp (Sp B.K)} {X S : SFT B.X} [Smooth X.π]
variable {v : B.V} {m : Model A X}

namespace Model

private lemma exists_min (w : Weak X) (m : Model A X) (v : B.V) :
    ∃ (z : X.X) (hz : X.π z = v.x) (k : ℤ),
      FibTop X.π z ∧ m.HasOrder (overOs hz) (osPt z) k ∧
      ∀ y (h : X.π y = v.x), ∃ l, k ≤ l ∧ m.HasOrder (overOs h) (osPt y) l := by
  have o (y : X.X) (h : X.π y = v.x) := m.exists_order (overOs h) (os_prime h)
    (osPt y) (X.π.smoothAt _)
  choose g r using o
  let ι := { y // X.π y = v.x ∧ FibTop X.π y }
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  have : Finite ι := finite_fibTop X.π v.x
  have : Nonempty ι := by
    obtain ⟨x,hx⟩ := w.hit m v
    obtain ⟨y,-,hy,t⟩ := exists_fibTop X.π x
    exact ⟨⟨y,hy.trans hx,t⟩⟩
  obtain ⟨⟨z,hz,t⟩,j⟩ := Finite.exists_min (fun y : ι => g y.val y.property.1)
  refine ⟨z,hz,_,t,r z hz,fun y h => ⟨_,?_,r y h⟩⟩
  obtain ⟨x,e,hx,tx⟩ := exists_fibTop X.π y
  obtain ⟨φ,hφ,eq⟩ := mv_osPt_le e
  rw [HasOrder.unique (osDense x) ((r y h).map φ hφ eq _) (r x (hx.trans h))]
  exact j ⟨_,hx.trans h,tx⟩

private lemma fib_map {L M N : Scheme.{0}} {f : L ⟶ N} {g : M ⟶ N}
    (j : L ⟶ M) (e : j ≫ g = f) {x : L}
    (t : FibTop f x) (h : j.SmoothAt x) : FibTop g (j x) := by
  obtain ⟨U,hx,s⟩ := h.nhds
  have t' : FibTop (U.ι ≫ f) ⟨x,hx⟩ :=
    fibTop_of_image U.ι rfl U.ι.isEmbedding.injective t
  exact t'.map (U.ι ≫ j) (by rw [Category.assoc,e])

open Hor
section
variable [Smooth S.π]
local notation "W" => S.prod X
local notation "p" => fst S X
local notation "q" => snd S X

/-- Translation sends a vertical generic over a minimum-order point
to a vertical generic. -/
private lemma key (f : AH S A)
    {z : X.X} {hz : X.π z = v.x} {k : ℤ}
    (o : m.HasOrder (overOs hz) (osPt z) k)
    (min : ∀ y (h : X.π y = v.x), ∃ l, k ≤ l ∧ m.HasOrder (overOs h) (osPt y) l)
    (w : (W).X) (tw : FibTop (W).π w) (eq : (q).hom w = z)
    (r : (m.translate f).Reg w) :
    ∃ y, ((ofHom p).join (m.translate f)).Rel w y ∧ FibTop (W).π y := by
  obtain ⟨U,i,g,u,_,hi,sp⟩ := r.spread
  have : Smooth U.π := by rw [← i.over]; infer_instance
  let j := pair (i ≫ p) g
  refine ⟨j.hom u,?_,?_⟩
  · have rg := (rel_ofHom p w).reg.join r
    have eq := loc_osPt u
    have t := (match_ofHom p (i.pt (osPt u))).join (sp (osPt u) eq)
    have a := rg.rel_of_match (osDense u) t (by rw [loc_pt,eq,hi])
    simpa only [← SFT.pt_comp, ← pair_pt, loc_pt, eq] using a
  have hv : U.π u = v.x := by
    rw [← over_apply i,hi,← over_apply q,eq,hz]
  let a := osPt u
  have ha := loc_osPt u
  let y := (q).pt (j.pt a)
  obtain ⟨l,kl,oy⟩ := min (loc y) (by rw [base_loc,support_osBase,hv])
  have et : j.hom.EtaleAt (loc a) := by
    refine translate_etale _ m f i j rfl (pair_fst ..) (overOs hv) (osDense _) a ?_ ?_ ?_ kl
    · intro _ _ _ _ b hb
      simpa only [j,pair_pt,snd_pairPt] using sp b (hb.trans ha)
    · obtain ⟨h,e⟩ := mv_osPt ((q).pt (i.pt a)) (z := z) (by rw [loc_pt,loc_pt,ha,hi,eq])
      exact o.map _ h e _
    · obtain ⟨h,e⟩ := mv_osPt y rfl
      exact oy.map _ h e _
  rw [ha] at et
  apply fib_map _ j.over _ et.smoothAt
  exact fibTop_of_image _ i.over i.hom.isEmbedding.injective (hi.symm ▸ tw)

end

theorem exists_testPoint (m : Model A X) (weak : Weak X) (c : HasCompactification X)
    (v : B.V) : ∃ z, TestPoint m v z := by
  obtain ⟨z,hz,k,t,o,min⟩ := exists_min weak m v
  refine ⟨z,hz,t,?_⟩
  intro S _ f w tw eq
  have hw := (over_apply (snd S X) w).symm.trans (eq ▸ hz)
  obtain ⟨x,e,hx,tx⟩ := exists_fibTop (S.prod X).π w
  have ex : (snd S X).hom x = z :=
    t (eq ▸ fmap_le _ e) (by rw [over_apply,hx,hw,hz])
  have vx := hx.trans hw
  obtain ⟨y,r,ty⟩ := key (hz := hz) f o min x tx ex (weak.reg _ tx vx)
  refine diagonal_reg (g := m.translate (-f)) c ?_ ?_ (fun _ h t => weak.reg _ t h)
    hw tw e vx r (weak.reg _ ty (r.base.trans vx))
  all_goals
    intro _ _ _ _ u a
    apply (m.rd u).injective
    simp

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Model
