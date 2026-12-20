module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.MonoBin
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Exporting a wall exchange through a cylinder

Suppose, at a target width and modulo a kernel, the two marker
arrows are obtained from the wall arrow by two commuting endomorphisms
which jointly cover. Then wall tests and joint marker tests
agree, by a finite rank argument.

The same hypothesis is inherited by an arbitrary spectator cylinder.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Sheet Arr Ob

variable {C : Sheet}

/-- Certificate for a switch from the `w` arrow to joint `s,t`. -/
structure Twist (X Y : C.Ob) (w s t : C.Arr) (K : C.Cut)
    (Z : C.Ob) (p f g : C.Arr) : Prop where
  wall : w :ₒ X ⟶ Y
  left : s :ₒ X ⟶ Y
  right : t :ₒ X ⟶ Y
  proj : p :ₒ Y ⟶ Z
  epi : p.Epi
  ker : p.ker = K
  on_f : f :ₒ Z ⟶ Z
  on_g : g :ₒ Z ⟶ Z
  cover : f.im ⊔ g.im = Z.full
  comm : f ⊚ g = g ⊚ f
  act_f : f ⊚ (p ⊚ w) = p ⊚ s
  act_g : g ⊚ (p ⊚ w) = p ⊚ t

/-- A switch certificate exists. -/
def Orients (X Y : C.Ob) (w s t : C.Arr) (K : C.Cut) : Prop :=
  ∃ Z p f g, Twist X Y w s t K Z p f g

namespace Orients
variable {X Y : C.Ob} {w s t : C.Arr} {K : C.Cut}

lemma exchange (o : Orients X Y w s t K)
    {ℓ : C.LocLen} [ℓ.Strict] (loc : ℓ.Local Y.full) :
    w.comap K = s.comap K ⊓ t.comap K := by
  obtain ⟨Z,p,f,g,h⟩ := o
  have loc' : ℓ.Local Z.full := by
    rw [← h.proj.tgt, ← h.epi.im]
    exact (show ℓ.Local p.src.full from h.proj.src ▸ loc).map _
  have joint := ker_inf_eq_bot_of_im_sup h.on_f h.on_g h.comm loc' h.cover
  rcases h with ⟨hw,hs,ht,hp,_,ker,hf,hg,_,_,l,r⟩
  rwₒ [← ker, ← ker_comp, ← ker_comp, ← ker_comp, ← l, ← r,
    ker_comp (g := f), ker_comp (g := g), ← comap_inf, joint, comap_bot]

lemma cross [C.Ab] [C.Tensor] [C.Rectangle] [C.RightExact]
    (o : Orients X Y w s t K)
    {V : C.Ob} {U : C.Cut} (u : U ≤ V.full) :
    Orients (V*X) (V*Y) (V.id*w) (V.id*s) (V.id*t) (V.cross Y U K) := by
  obtain ⟨Z,p,f,g,hw,hs,ht,hp,epi,ker,hf,hg,c,m,l,r⟩ := o
  refine ⟨V.quot U * Z, V.proj U * p, (V.quot U).id * f, (V.quot U).id * g,
    by wt, by wt, by wt, by wt, (V.epi_proj U).mul epi,
    ?_, by wt, by wt, ?_, ?_, ?_, ?_⟩
  · rw [(V.epi_proj U).ker_mul epi, ker_proj u, ker, src_proj, hp.src]
  · rw [im_mul, im_mul, im_id, ← Cut.mul_sup_cut, c, full_mul]
  · rwₒ [← id_mul_comp, ← id_mul_comp, m]
  · rwₒ [← comp_mul_comp, ← comp_mul_comp, ← comp_mul_comp, l, id_comp]
  · rwₒ [← comp_mul_comp, ← comp_mul_comp, ← comp_mul_comp, r, id_comp]

end Orients

/-- `K` filled by wall images from cuts mapping into `K` via `s`,
modulo alternate wall `v`. -/
def Filled (w v s : C.Arr) (K : C.Cut) : Prop :=
  K ≤ v.im ⊔ w.map (s.comap K)

namespace Filled
variable {w v s : C.Arr} {K L : C.Cut}

lemma sup (k : Filled w v s K) (l : Filled w v s L) :
    Filled w v s (K ⊔ L) :=
  sup_le (le_trans k (sup_le_sup_left (w.map_mono (s.comap_mono le_sup_left)) _))
    (le_trans l (sup_le_sup_left (w.map_mono (s.comap_mono le_sup_right)) _))

lemma of_generated {ι : Type*} {P : ι → C.Cut}
    (le : ∀ i, P i ≤ K)
    (gen : ∀ L, (∀ i, P i ≤ L) → K ≤ L)
    (fill : ∀ i, Filled w v s (P i)) : Filled w v s K :=
  gen _ (fun i => le_trans (fill i)
    (sup_le_sup le_rfl (w.map_mono (s.comap_mono (le i)))))

lemma of_cover {A : C.Ob} {i j w' v' s' : C.Arr}
    (src : i.src = A) (tgt : j.tgt = s.src)
    (cover : w'.im ⊔ v'.im = A.full)
    (cw : w ⊚ j = i ⊚ w')
    (cv : v ⊚ j = i ⊚ v')
    (cs : s ⊚ j = i ⊚ s') :
    Filled w v s i.im := by
  have h : j.im ≤ s.comap i.im := by
    rw [← map_le_iff_le_comap (by wt), ← im_comp, cs]
    exact im_comp_le_im ..
  have eq : i.im = (w ⊚ j).im ⊔ (v ⊚ j).im := by
    rw [cw,cv, im_comp, im_comp, ← Arr.map_sup, cover, map_full src]
  refine le_trans eq.le (sup_le ?_ ((im_comp_le_im ..).trans le_sup_left))
  rw [im_comp]
  exact (w.map_mono h).trans le_sup_right

lemma reflects (fill : Filled w v s K)
    {v₀ s₀ : C.Arr}
    (ws : w.src = s.src)
    (hz : w.comap v.im ≤ v₀.im)
    (cv : s ⊚ v₀ = v ⊚ s₀)
    (kill : v.im ≤ K) :
    w.comap K ≤ s.comap K := by
  have hk : w.comap v.im ≤ s.comap K := by
    rw [← map_le_iff_le_comap (by wt)]
    apply (s.map_mono hz).trans
    rw [← im_comp, cv]
    exact (im_comp_le_im ..).trans kill
  apply (w.comap_mono fill).trans
  rw [comap_sup_map]
  exact sup_le hk inf_le_left

end Filled

namespace Orients

private lemma cover_epi {p w v : C.Arr} {Y : C.Ob}
    (hp : p.src = Y) (e : p.Epi) (cover : w.im ⊔ v.im = Y.full)
    (h : v.im ≤ p.ker) : (p ⊚ w).Epi := by
  have h0 : p.map v.im = ⊥ := (Arr.map_eq_bot_iff (f := p) (h.trans (by wt))).mpr h
  rw [Epi, im_comp, tgt_comp, ← e.im, ← map_full hp, ← cover, Arr.map_sup, h0, sup_bot_eq]

/-- Wall exchange criterion.

`w,v,s,t` at the final step. `w₀,v₀,s₀,t₀` at the previous one.
Assumptions: two cover pairs (wall pair also at previous step),
commutativity, Koszul one direction for walls; target cut kills
alternate wall and satisfies the filling condition.
-/
lemma of_filled [C.Coker]
    {X Y : C.Ob} {w v s t w₀ v₀ s₀ t₀ : C.Arr} {K : C.Cut}
    (hw : w :ₒ X ⟶ Y)
    (hs : s :ₒ X ⟶ Y)
    (ht : t :ₒ X ⟶ Y)
    (cw : w.im ⊔ v.im = Y.full)
    (cw₀ : w₀.im ⊔ v₀.im = X.full)
    (c : s.im ⊔ t.im = Y.full)
    (wv : w ⊚ v₀ = v ⊚ w₀)
    (sw : s ⊚ w₀ = w ⊚ s₀)
    (tw : t ⊚ w₀ = w ⊚ t₀)
    (sv : s ⊚ v₀ = v ⊚ s₀)
    (tv : t ⊚ v₀ = v ⊚ t₀)
    (st : s ⊚ t₀ = t ⊚ s₀)
    (kos : w.comap v.im ≤ v₀.im)
    (k : K ≤ Y.full) (kill : v.im ≤ K)
    (fill_s : Filled w v s K)
    (fill_t : Filled w v t K) :
    Orients X Y w s t K := by
  let p := Y.proj K
  let Z := Y.quot K
  have hp : p :ₒ Y ⟶ Z := proj_on ..
  have epi : p.Epi := epi_proj ..
  have ker : p.ker = K := ker_proj k
  have e := cover_epi hp.src epi cw (ker.symm ▸ kill)
  let f := (p ⊚ s).outOf (p ⊚ w)
  let g := (p ⊚ t).outOf (p ⊚ w)
  have hf : f :ₒ Z ⟶ Z := by unfold f; wt
  have hg : g :ₒ Z ⟶ Z := by unfold g; wt
  have act_f : f ⊚ (p ⊚ w) = p ⊚ s := by
    refine outOf_comp e (by wt) ?_
    rwₒ [ker_comp, ker_comp, ker]
    exact fill_s.reflects (by wt) kos sv kill
  have act_g : g ⊚ (p ⊚ w) = p ⊚ t := by
    refine outOf_comp e (by wt) ?_
    rwₒ [ker_comp, ker_comp, ker]
    exact fill_t.reflects (by wt) kos tv kill
  refine ⟨Z,p,f,g,hw,hs,ht,hp,epi,ker,hf,hg,?_,?_,act_f,act_g⟩
  · apply le_antisymm (sup_le (by wt) (by wt))
    rw [← hp.tgt, ← epi.im, ← map_full hp.src, ← c, Arr.map_sup,
      ← im_comp, ← im_comp, ← act_f, ← act_g]
    exact sup_le_sup (im_comp_le_im ..) (im_comp_le_im ..)
  have k₀ : v₀.im ≤ (p ⊚ w).ker := by
    have hv : v₀.im ≤ w.src.full := by
      rw [hw.src, ← cw₀]; exact le_sup_right
    rwₒ [ker_comp, ker, ← map_le_iff_le_comap hv, ← im_comp, wv]
    exact (im_comp_le_im ..).trans kill
  have e₀ := cover_epi (by wt) e cw₀ k₀
  have gf : g ⊚ ((p ⊚ w) ⊚ w₀) = (p ⊚ w) ⊚ t₀ := by
    rw [← comp_assoc, act_g, comp_assoc, tw, ← comp_assoc]
  have fg : f ⊚ ((p ⊚ w) ⊚ w₀) = (p ⊚ w) ⊚ s₀ := by
    rw [← comp_assoc, act_f, comp_assoc, sw, ← comp_assoc]
  refine e₀.cancel (by wt) (by wt) ?_
  rw [comp_assoc f, comp_assoc g, gf, fg, ← comp_assoc f, ← comp_assoc g, act_f, act_g,
      comp_assoc, comp_assoc, st]

end Orients
end OAI.NumberTheory.BSD.RADCOM.Paired
