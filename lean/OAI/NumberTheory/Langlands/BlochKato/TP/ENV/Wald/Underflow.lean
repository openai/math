module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Well
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Whorl

/-!
# Meromorphic compatibility for a paid seam crossing

Spotwise decompose after fixing monochrome finite labels on the fan.
There the movement, followed by the universal peek, agrees with the
printed constant action following the other peek (Etch). The movement
and the peek are literal slot maps; meromorphically they give the
action switch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Evaluating operators meromorphically
-/

section

open Studio Fabric CMP

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B}
  (g : A.Billed)

variable {F : Fabric R (Paint K)} {k j : Set (Paint K)} {X Y : Test}
  {d r : Paint K} {M : Coef}

/-- Application to an ordinary fiber representative equals the given
meromorphic value after sufficient payment. -/
def Emits (e : A.cut X = k) (z : (F.w d).space) (f : F.Op (S.F M) k r) (u : A.Z M X) :=
  ∃ a, Pegs K X.face a ∧ ∃ i : d + r ≤ a,
    ((A.place M X e).emb a).f ((f.map i).f ((F.rf k d).f z)) = u

namespace Emits

variable {e : A.cut X = k} {z : (F.w d).space} {f : F.Op (S.F M) k r} {u : A.Z M X}

lemma unique (h : Emits e z f u)
    {s} {b : F.Op (S.F M) k s} {v} (i : Emits e z b v)
    (m : f.Matches b) : u = v := by
  obtain ⟨a,pa,ia,rfl⟩ := h
  obtain ⟨c,pc,ic,rfl⟩ := i
  obtain ⟨l,p,x,y⟩ := directed_mist K X.face a pa c pc
  rw [← (A.place _ _ e).up pa p x, ← (A.place _ _ e).up pc p y,
    Op.post_apply,Op.post_apply,m.map (ia.trans x) (ic.trans y)]

include g

lemma cover (M) (e : A.cut X = k) (w : A.cut Y = j) (q : Y ≤ X) :
    (S.F M).Covers k j := fun d => (g.place_to M e w q d).den

lemma plain (h : Emits e z f u) (w : A.cut Y = j) (q : Y ≤ X) :
    Emits w z (f.restrict (cover g M e w q)) ((A.plain M q).f u) := by
  obtain ⟨a,p,i,rfl⟩ := h
  refine ⟨a,p.widen q.1.1,i,?_⟩
  rw [g.place_fits M e w q p, Op.restrict_rf_apply]
  rfl

lemma map (h : Emits e z f u) {N : Coef} (p : M →+ N) :
    Emits e z ((S.op p k).putL f) ((A.map p X).f u) := by
  obtain ⟨a,q,i,rfl⟩ := h
  exact ⟨a,q,i,by rw [Op.putL_map,S.op_diag,g.place_map e p q]; rfl⟩

end Emits

end

/-!
## Meromorphic compatibility for a paid seam crossing
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}
variable {X Y : Fan} {x y : ℕ} {k j : Set (Paint K)}
  {a c a' c' : ℝ} {m : ℕ}
  {h : Base X x k} {h' : Base Y y j}

namespace Well

variable (u : Well O g h a c m)
    (v : Well O g h' a' c' m)
    (q : X ≤ Y)
    {E : Seam K} (edge : turn ((X.win y).run K) = E)
    (mem : {seam x y E} ⊆ k)
    {fee : Paint K}
    {l r b : ℝ}
    (price : O.Price D x y E a c a' c' l r b fee)

private lemma emit_source {d} (p₀ : Pegs K X.face d) (z) :
    Emits (h.cut A) z (tap O x a c m k)
      ((u.site.port.emb d).f ((((T.patch x a c).F m).rf k d).f z)) :=
  ⟨_,p₀.add (h.due_pegs O a c m),le_rfl,(u.emb _ _).symm⟩

private lemma emit_target {d e} (p₀ : Pegs K X.face e) (i : d + fee ≤ e) (z) :
    Emits (h.cut A) z ((tub O x y E a c a' c' fee m).cut mem)
      ((u.site.port.emb e).f
        (((((T.move x y E a c a' c' fee).op m).cut mem).map i).f
          ((((T.patch y a' c').F m).rf k d).f z))) := by
  refine ⟨_,p₀.add (h.due_pegs O a c m),
    (add_assoc ..).symm.le.trans (add_le_add_left i _),?_⟩
  rw [tub,Op.cut_comp,tap_cut,Op.comp_map _ _ i le_rfl,u.emb]
  rfl

include price edge in
theorem fits_move
    (cut : ∀ Z, A.cut Z = Z.cut K)
    (etch : Etch O ρ D)
    (hr : Continuous (ρ : _ → _))
    (act : Dye.Action (fun g => digits.mat m (ρ g)))
    {d e} (pd : Pegs K Y.face d) (pe : Pegs K X.face e)
    (i : d + fee ≤ e) (cov : ((T.patch y a' c').F m).Covers j k) :
    v.site.port.Fits u.site.port
      (A.shift (fun g => digits.mat m (ρ g)) (Fan.test_mono q))
      (((((T.move x y E a c a' c' fee).op m).cut mem).map i).comp (cov.map d)) := by
  have hy : y ∈ X.leaves := Finset.mem_erase.mpr
    ⟨h.1 ▸ price.ne.symm,q.1 h'.mem⟩
  intro z
  obtain ⟨z,rfl⟩ := ((T.patch y a' c').F m).rf_surj j d z
  rw [DC.Hom.comp_f,LinearMap.comp_apply,cov.map_rf,← sub_eq_zero]
  apply g.spot
  intro G _
  let τ := G X.root * (G y)⁻¹
  obtain ⟨F,hF⟩ := choose_print_level hr m τ
  let Z := whorl X G F
  have sub : Z ≤ X.test := whorl_le ..
  refine ⟨Z,sub,rfl,whorl_contains X G F,?_⟩
  have ht := hF τ rfl
  have acts : ∀ G' ∈ Z.labels,
      digits.mat m (ρ (G' X.test.root * (G' Y.test.root)⁻¹)) = digits.mat m (ρ τ) := by
    intro G' hG'
    have yy : Y.test.root = y := h'.1
    rw [yy]
    exact AddMonoidHom.ext fun _ => funext fun _ =>
      ((hF _ (whorl_label hy hG')).mat _ _).trans (ht.mat _ _).symm
  rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply, ← DC.Hom.comp_f,
    g.swatch act (Fan.test_mono q) sub _ acts, DC.Hom.comp_f,LinearMap.comp_apply]
  symm
  refine Emits.unique ((u.emit_target mem pe i z).plain g (cut Z) sub)
    (((v.emit_source pd z).plain g (cut Z) (sub.trans (Fan.test_mono q))).map g _) ?_

  let σ := F.proj τ
  have hue : {seam x y (E.piece F σ)} ⊆ Z.cut K := by
    rw [← edge, ← h.1]
    exact Set.singleton_subset_iff.mpr (whorl_mem hy)
  have hmono := (etch.tub_matches price (Seam.piece_nonneg price.sash.nonneg F σ)
    (Seam.piece_le price.sash.nonneg F σ) ht
    (fun z hz => hF _ (E.monoHue_piece F σ z hz))).cut hue
  rw [Op.cut_putL,tap_cut,Op.cut,Op.cut,S.restrict_op] at hmono
  rw [Op.restrict_restrict] at hmono
  rw [tap_restrict,Op.cut,Op.restrict_restrict]
  exact hmono

end Well

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
