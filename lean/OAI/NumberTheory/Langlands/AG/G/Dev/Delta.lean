module

public import OAI.NumberTheory.Langlands.AG.G.Dev.Weight
public import OAI.NumberTheory.Langlands.AG.SimpleStalk
public import OAI.NumberTheory.Langlands.AG.K0.Volume

/-!
# Boundary difference via a common lattice

For coherent sheaves of support dimension ≤ i, focused at the dimension-i point x,
and identification of their stalks at x, we construct the relative difference in
G with support dimension < i via the K0 volume in the skyscraper target. We derive
that for an automorphism given by a unit on a semisimple stalk, the difference is
a multiple of the rank-one boundary cochain.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

abbrev St (x : X.Pt) := QC.ev (stalkPoint x)
abbrev At (x : X.Pt) (M : QC X) : ModuleCat.{0} (stalk x) := (St x).obj M

/-- Sky module representing maps from stalks, with its expected stalk. -/
structure Sky (x : X.Pt) (L : ModuleCat.{0} (stalk x)) where
  sheaf : QC X
  iso : At x sheaf ≅ L
  global (M : QC X) : Function.Bijective
    (fun f : M ⟶ sheaf => (St x).map f ≫ iso.hom)

class SkyAPI (k : Type) [Field k] : Prop where
  sky {X : Space k} [FTSep X] (x : X.Pt) (L) : Nonempty (Sky x L)
  left {X : Space k} [FTSep X] (x : X.Pt) : PreservesFiniteLimits (St x)

variable {L : ModuleCat.{0} (stalk x)}

def Sky.lift (s : Sky x L) (f : At x M ⟶ L) : M ⟶ s.sheaf :=
  ((s.global M).2 f).choose

lemma Sky.fac (s : Sky x L) (f : At x M ⟶ L) :
    (St x).map (s.lift f) ≫ s.iso.hom = f :=
  ((s.global M).2 f).choose_spec

lemma Sky.lift_iso (s : Sky x L) (f : At x M ≅ L) : IsIso ((St x).map (s.lift f.hom)) := by
  rw [(Iso.eq_comp_inv _).mpr (s.fac f.hom)]
  infer_instance

lemma at_zero : IsZero (At x M) ↔ M.stalkLength x = 0 := by
  rw [QC.stalkLength, Module.length_eq_zero_iff, ModuleCat.isZero_iff_subsingleton]
  rfl

variable [FTSep X] [SkyAPI k]

attribute [local instance] SkyAPI.left

/-- D of two focused lattices with their identification over x. -/
def delta (i : ℤ) (e : At x M ≅ At x N) : filt X (i-1) :=
  let s := (SkyAPI.sky x (At x N)).some
  K0.vol (Low i) (s.lift e.hom) (s.lift (M := N) (𝟙 _))

variable [GLengthAPI k] [GBasic k]

lemma kernel_low (hm : Focus i x M) (f : M ⟶ N) (hf : IsIso ((St x).map f)) :
    Low i (kernel f) := by
  apply Focus.low ((sq _).mono (kernel.ι f) inferInstance hm)
  exact at_zero.mp ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (St x) f))

lemma small (hm : Focus i x M) (hn : Focus i x N) (f : M ⟶ N)
    (hf : IsIso ((St x).map f)) : K0.IsSmall (Low i) f := by
  refine ⟨kernel_low hm f hf, ?_⟩
  apply Focus.low ((sq _).epi (cokernel.π f) inferInstance hn)
  exact at_zero.mp ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (St x) f))

omit [GLengthAPI k] [SkyAPI k] in
lemma focus_pullback (hm : Focus i x M) (hn : Focus i x N)
    (f : M ⟶ P) (g : N ⟶ P) : Focus i x (pullback f g) := by
  refine (sq _).mono (biprod.lift (pullback.fst f g) (pullback.snd f g)) ⟨?_⟩
    ((serre _).biprod hm hn)
  intro Z u v h
  apply pullback.hom_ext
  · simpa using h =≫ biprod.fst
  · simpa using h =≫ biprod.snd

omit [GLengthAPI k] in
lemma span (hm : Focus i x M) (hn : Focus i x N) (e : At x M ≅ At x N) :
    ∃ (S : QC X) (f : S ⟶ M) (g : S ⟶ N),
      Focus i x S ∧ IsIso ((St x).map f) ∧ IsIso ((St x).map g) ∧
      (St x).map f ≫ e.hom = (St x).map g := by
  obtain ⟨s⟩ := SkyAPI.sky x (At x N)
  let a := s.lift e.hom
  let b := s.lift (M := N) (𝟙 _)
  have sq := (IsPullback.of_hasPullback a b).map (St x)
  refine ⟨_, _, _, focus_pullback hm hn a b,
    sq.isIso_fst_of_isIso (s.lift_iso (Iso.refl _)),
    sq.flip.isIso_fst_of_isIso (s.lift_iso e), ?_⟩
  simpa only [a,b,Category.assoc,s.fac,Category.comp_id] using sq.w =≫ s.iso.hom

lemma delta_span (hm : Focus i x M) (hn : Focus i x N) (e : At x M ≅ At x N)
    (hp : Focus i x P) (f : P ⟶ M) (g : P ⟶ N)
    (hf : IsIso ((St x).map f))
    (w : (St x).map f ≫ e.hom = (St x).map g) :
    delta i e = K0.index (Low i) f - K0.index (Low i) g := by
  have hg : IsIso ((St x).map g) := by rw [← w]; infer_instance
  let s := (SkyAPI.sky x (At x N)).some
  refine ((serre _).volumeLaws.common (kernel_low hm _ (s.lift_iso e))
    (kernel_low hn _ (s.lift_iso (Iso.refl _)))
    (small hp hm f hf) (small hp hn g hg) ?_).2
  apply (s.global P).1
  dsimp only
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    s.fac, s.fac, Iso.refl_hom, Category.comp_id, w]

lemma delta_map (hm : Focus i x M) (hn : Focus i x N)
    (e : At x M ≅ At x N) (f : M ⟶ N) (w : (St x).map f = e.hom) :
    delta i e = -K0.index (Low i) f := by
  rw [delta_span hm hn e hm (𝟙 _) f (by infer_instance)
      (by rw [(St x).map_id, Category.id_comp, w]),
    K0.index_iso, zero_sub]

lemma delta_trans (hm : Focus i x M) (hn : Focus i x N) (hp : Focus i x P)
    (e : At x M ≅ At x N) (e' : At x N ≅ At x P) :
    delta i (e ≪≫ e') = delta i e + delta i e' := by
  obtain ⟨S, a,b, hs,ha,hb,w⟩ := span hm hn e
  obtain ⟨T, c,d, ht,hc,hd,w'⟩ := span hn hp e'
  let u := pullback.fst b c
  let v := pullback.snd b c
  have h := focus_pullback hs ht b c
  have hu : IsIso ((St x).map u) :=
    ((IsPullback.of_hasPullback b c).map (St x)).isIso_fst_of_isIso hc
  have hf : IsIso ((St x).map (u ≫ a)) := by rw [Functor.map_comp]; infer_instance
  have hg : IsIso ((St x).map (u ≫ b)) := by rw [Functor.map_comp]; infer_instance
  have p : (St x).map (u ≫ a) ≫ e.hom = (St x).map (u ≫ b) := by
    rw [Functor.map_comp, Category.assoc, w, ← Functor.map_comp]
  have q : (St x).map (u ≫ b) ≫ e'.hom = (St x).map (v ≫ d) := by
    rw [show u ≫ b = v ≫ c from pullback.condition, Functor.map_comp,
      Category.assoc, w', ← Functor.map_comp]
  rw [delta_span hm hn e h _ _ hf p, delta_span hn hp e' h _ _ hg q,
    delta_span hm hp (e ≪≫ e') h _ (v ≫ d) hf
      (by rw [Iso.trans_hom, ← Category.assoc, p, q])]
  abel

lemma incl_index (hx : iDim x = i) (hm : Focus i x M) (hn : Focus i x N)
    (f : M ⟶ N) (hf : IsIso ((St x).map f)) :
    incl _ (dimLE X i) (K0.index (Low i) f) = cl _ N - cl _ M := by
  have h := small hm hn f hf
  have hi := dimLE_mono (X := X) (show i-1 ≤ i by omega)
  rw [← (serre _).volumeLaws.index_mem f (rein hx hm) (rein hx hn),
    K0.index_eq, K0.index_eq, map_sub, incl_cl hi h.coker, incl_cl hi h.ker]

lemma incl_delta (hx : iDim x = i) (hm : Focus i x M) (hn : Focus i x N)
    (e : At x M ≅ At x N) :
    incl _ (dimLE X i) (delta i e) = cl _ M - cl _ N := by
  obtain ⟨S, a,b, hs,ha,hb,w⟩ := span hm hn e
  rw [delta_span hm hn e hs _ _ ha w, map_sub, incl_index hx hs hm a ha,
    incl_index hx hs hn b hb]
  abel

open SimpleStalk
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

def dscale (i : ℤ) (M : QC X) (u : (stalk x)ˣ) : filt X (i-1) :=
  delta i (scale (At x M) u)

lemma dscale_iso (hm : Focus i x M) (hn : Focus i x N) (e : At x M ≅ At x N)
    (u : (stalk x)ˣ) :
    dscale i M u = dscale i N u := by
  unfold dscale
  apply add_right_cancel (b := delta i e)
  rw [← delta_trans hm hm hn, add_comm, ← delta_trans hm hn hn]
  exact congrArg _ (Iso.ext (scale_nat _ _))

omit [SkyAPI k] [GLengthAPI k] [GBasic k] in
private lemma map_bp {Q : QC X} (a : M ⟶ P) (b : N ⟶ Q) :
    (St x).map (biprod.map a b) ≫ ((St x).mapBiprod P Q).hom =
    ((St x).mapBiprod M N).hom ≫ biprod.map ((St x).map a) ((St x).map b) := by
  apply biprod.hom_ext <;> simp only [Functor.mapBiprod_hom, Category.assoc,
    biprod.map_fst, biprod.map_snd, biprod.lift_fst, biprod.lift_snd,
    biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← Functor.map_comp]

omit [SkyAPI k] [GLengthAPI k] [GBasic k] [FTSep X] in
private lemma scale_bp (A B : ModuleCat.{0} (stalk x)) (u : (stalk x)ˣ) :
    (scale (A ⊞ B) u).hom = biprod.map (scale A u).hom (scale B u).hom := by
  apply biprod.hom_ext <;> rw [scale_nat] <;> simp

lemma dscale_bp (hm : Focus i x M) (hn : Focus i x N) (u : (stalk x)ˣ) :
    dscale i (M ⊞ N) u = dscale i M u + dscale i N u := by
  obtain ⟨S,a,c,hs,ha,hc,w⟩ := span hm hm (scale _ u)
  obtain ⟨T,b,d,ht,hb,hd,w'⟩ := span hn hn (scale _ u)
  have h := (serre _).biprod hm hn
  have hi : IsIso ((St x).map (biprod.map a b)) := by
    rw [(Iso.eq_comp_inv _).mpr (map_bp a b)]
    have : IsIso (biprod.map ((St x).map a) ((St x).map b)) :=
      inferInstanceAs (IsIso (biprod.mapIso (asIso ((St x).map a)) (asIso ((St x).map b))).hom)
    infer_instance
  unfold dscale
  rw [delta_span hm hm _ hs _ _ ha w, delta_span hn hn _ ht _ _ hb w',
    delta_span h h _ ((serre _).biprod hs ht) _ (biprod.map c d) hi,
    (serre _).index_biprod (small hs hm a ha) (small ht hn b hb),
    (serre _).index_biprod (small hs hm c hc) (small ht hn d hd)]
  · abel
  · rw [← cancel_mono ((St x).mapBiprod M N).hom, map_bp, Category.assoc,
      scale_nat, ← Category.assoc, map_bp, scale_bp, Category.assoc,
      cancel_epi]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, w, biprod.map_fst]
    · rw [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, w', biprod.map_snd]

/-- The boundary cochain. -/
def bead (i : ℤ) (x : X.Pt) (u : (stalk x)ˣ) := dscale i (pointSheaf x) u

lemma bead_incl (hx : iDim x = i) (u : (stalk x)ˣ) :
    incl _ (dimLE X i) (bead i x u) = 0 :=
  (incl_delta hx (pearl_point hx).focus (pearl_point hx).focus _).trans (sub_self _)

lemma bead_pow (hx : iDim x = i) (u : (stalk x)ˣ) (n : ℕ) :
    bead i x (u^n) = n • bead i x u := by
  have h := (pearl_point hx).focus
  have mul (a b : (stalk x)ˣ) : bead i x (a*b) = bead i x a + bead i x b := by
    unfold bead dscale
    rw [scale_mul, delta_trans h h h]
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    have := mul 1 1
    simpa using this
  | succ n ih => rw [pow_succ, mul, ih, succ_nsmul]

open scoped ZeroObject

private lemma model (hx : iDim x = i) (n : ℕ) (u : (stalk x)ˣ) :
    ∃ M : QC X, Focus i x M ∧ Nonempty (At x M ≅ copies _ n) ∧
    dscale i M u = n • bead i x u := by
  induction n with
  | zero =>
    have h : Focus i x 0 := (serre _).zero (isZero_zero _)
    have ha := (St x).map_isZero (isZero_zero _)
    have hc : IsZero (copies (stalk x) 0) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    refine ⟨0, h, ⟨ha.iso hc⟩, ?_⟩
    rw [dscale, delta_map h h _ (𝟙 _) (ha.eq_of_src _ _), K0.index_iso,
      neg_zero, zero_smul]
  | succ n ih =>
    obtain ⟨N,hn,⟨e⟩,he⟩ := ih
    have p := pearl_point hx
    obtain ⟨l⟩ := iso_res (M := At x _) p.length
    refine ⟨_, (serre _).biprod p.focus hn,
      ⟨(St x).mapBiprod _ _ ≪≫ biprod.mapIso l e ≪≫ (copies_succ n).some⟩, ?_⟩
    rw [dscale_bp p.focus hn, he, succ_nsmul, add_comm]
    rfl

lemma dscale_copies (hx : iDim x = i) (hm : Focus i x M)
    {n : ℕ} (e : At x M ≅ copies _ n) (u : (stalk x)ˣ) :
    dscale i M u = n • bead i x u := by
  obtain ⟨N,hn,⟨l⟩,h⟩ := model hx n u
  exact (dscale_iso hm hn (e ≪≫ l.symm) _).trans h

end OAI.NumberTheory.Langlands.AG.G.Dev
