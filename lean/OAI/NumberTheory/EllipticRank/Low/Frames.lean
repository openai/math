module
public import OAI.NumberTheory.EllipticRank.Low.Twin
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

namespace Tune

theorem shot_mono (t : Tune G L) {F : X ⟶ₕ Y} (h : F.Injective) :
    (t.shot F).Injective := by
  rw [← Hom.ker_eq_bot_iff, t.shot_ker, h.ker]
  simp [cell]

theorem shot_epi (t : Tune G L) {F : X ⟶ₕ Y} (h : F.Surjective) :
    (t.shot F).Surjective := by
  rw [← Hom.range_eq_top_iff, t.shot_range, h.range]
  simp (disch := licit) [cell]

end Tune
namespace Portal

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem Maps.mono (h : a.Maps b F f) (k : F.Injective) : f.Injective :=
  Hom.ker_eq_bot_iff.mp (h.ker.eq a.bot k.ker)

theorem Maps.epi (h : a.Maps b F f) (k : F.Surjective) : f.Surjective :=
  Hom.range_eq_top_iff.mp (h.range.eq b.top k.range)

theorem Maps.bij (h : a.Maps b F f) (k : F.Bijective) : f.Bijective :=
  ⟨h.mono k.1, h.epi k.2⟩

theorem Maps.cancel_mono {H : Z ⟶ₕ X} {g : z ⟶ₕ x}
    (k : c.Maps b (F.comp H) (f.comp g)) (h : a.Maps b F f) (m : F.Injective) :
    c.Maps a H g := by
  intro p
  apply h.mono m
  rw [← h, ← Hom.comp_apply, ← Tune.shot_comp, k]
  simp

theorem Maps.cancel_epi {H : Y ⟶ₕ Z} {g : y ⟶ₕ z}
    (k : a.Maps c (H.comp F) (g.comp f)) (h : a.Maps b F f) (m : F.Surjective) :
    b.Maps c H g := by
  intro p
  obtain ⟨p,rfl⟩ := t.shot_epi m p
  rw [← Hom.comp_apply, ← Tune.shot_comp, k, h]; simp

theorem exists_left (m : F.Injective) (n : f.Injective)
    (h : b.Matches F.range f.range) :
    ∃ a, Maps a b F f := by
  have s := t.shot_mono m
  have ex (p) : ∃ q, b.view (t.shot F p) = f q := by
    simpa [eq_comm, ← t.shot_range, s.eq_iff, hx_mem] using h (t.shot F p)
  choose g hg using ex
  have inj : Function.Injective g := by
    intro p q e
    apply s
    apply b.view.injective; rw [hg,hg,e]
  have sur : Function.Surjective g := by
    intro q
    have r := (h (b.view.symm (f q))).mpr (by simp [hx_mem])
    rw [← t.shot_range, Hom.mem_range] at r
    obtain ⟨p,hp⟩ := r
    refine ⟨p, n ?_⟩
    rw [← hg, hp]; simp
  have add (p q) : g (p+q) = g p + g q := by
    apply n
    simp [← hg]
  let e : _ ≃+ _ := ⟨Equiv.ofBijective g ⟨inj,sur⟩, add⟩

  refine ⟨⟨e,?_⟩,hg⟩
  intro U u k
  rw [← m.dim_image, ← n.dim_image]
  apply b.mass
  intro p
  rw [← t.shot_image, Hom.mem_image, Hom.mem_image, e.surjective.exists]
  have R (p) : b.view (t.shot F p) = f (e p) := hg p
  simp only [k, ← R, b.view.injective.eq_iff]

theorem dim_epi (m : F.Surjective) (V : Y.Sub) :
    V.dim = (F.preimage V).dim - F.ker.dim := by
  have k : F.ker ≤ F.preimage V := by intro s p h; simp [Hom.mem_ker.mp h]
  have e := F.dim_inf_ker_add_image (F.preimage V)
  rw [inf_eq_right.mpr k, m.image_preimage] at e
  rw [← e]; abel

theorem exists_right (m : F.Surjective) (n : f.Surjective)
    (h : a.Matches F.ker f.ker) :
    ∃ b, Maps a b F f := by
  have s := t.shot_epi m
  choose lift sec using show ∀ q : (t.film Y).El t.obs, ∃ p, t.shot F p = q from fun q => s q
  have eqn (p q) : t.shot F p = t.shot F q ↔ f (a.view p) = f (a.view q) := by
    simpa [← t.shot_ker, sub_eq_zero] using h (p-q)
  let g q := f (a.view (lift q))
  have hg (p) : g (t.shot F p) = f (a.view p) := (eqn _ p).mp (sec _)
  have inj : Function.Injective g := by
    intro p q e
    simpa [sec] using (eqn _ _).mpr e
  have sur : Function.Surjective g := by
    intro q
    obtain ⟨q,rfl⟩ := n q
    obtain ⟨p,rfl⟩ := a.view.surjective q
    exact ⟨_,hg p⟩
  have add (p q) : g (p+q) = g p + g q := by
    obtain ⟨p,rfl⟩ := s p
    obtain ⟨q,rfl⟩ := s q
    rw [← Hom.apply_add, hg, hg, hg]; simp
  let e : _ ≃+ _ := ⟨Equiv.ofBijective g ⟨inj,sur⟩, add⟩
  refine ⟨⟨e,?_⟩,hg⟩
  intro V v k
  rw [dim_epi m, dim_epi n]
  refine Tune.Span.sub (a.mass _ _ ?_) h.dim
  intro p
  have hg' : e (t.shot F p) = f (a.view p) := hg p
  rw [← t.shot_preimage, Hom.mem_preimage, k, hg', Hom.mem_preimage]

theorem Matches.exists_obj (h : a.Matches U u) :
    ∃ c, Maps c a U.inc u.inc :=
  exists_left U.inc_injective u.inc_injective (by simpa using h)
theorem Matches.exists_quo (h : a.Matches U u) :
    ∃ c, Maps a c U.proj u.proj :=
  exists_right U.proj_surjective u.proj_surjective (by simpa using h)

def Matches.obj (h : a.Matches U u) : Portal t U.obj u.obj := h.exists_obj.choose
def Matches.quo (h : a.Matches U u) : Portal t U.quo u.quo := h.exists_quo.choose

theorem Matches.inc (h : a.Matches U u) : h.obj.Maps a U.inc u.inc := h.exists_obj.choose_spec
theorem Matches.proj (h : a.Matches U u) : a.Maps h.quo U.proj u.proj := h.exists_quo.choose_spec

theorem Maps.subMap (h : a.Maps b F f) (s : a.Matches U u) (r : b.Matches V v) (H h') :
    s.obj.Maps r.obj (F.subMap U V H) (f.subMap u v h') := by
  refine Maps.cancel_mono ?_ r.inc V.inc_injective
  rw [show V.inc.comp _ = F.comp U.inc by ext; simp,
      show v.inc.comp _ = f.comp u.inc by ext; simp]
  exact h.comp s.inc

theorem Maps.quoMap (h : a.Maps b F f) (s : a.Matches U u) (r : b.Matches V v) (H h') :
    s.quo.Maps r.quo (F.quoMap U V H) (f.quoMap u v h') := by
  refine Maps.cancel_epi ?_ s.proj U.proj_surjective
  rw [show Hom.comp _ U.proj = V.proj.comp F by ext; simp,
      show Hom.comp _ u.proj = v.proj.comp f by ext; simp]
  exact r.proj.comp h

end Portal
