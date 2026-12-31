module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Ground
import OAI.NumberTheory.Langlands.CopiesBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tie
import OAI.NumberTheory.Langlands.SeriesHeight

/-!
# Pooling colors above a smaller Galois field

The score pairing at the top field pulls back along Album.
Thus resonance for bills on the larger field's places while
retaining all triangle mates (and the normalized cost ratio).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Mixed

variable {g : ℕ} {τ : PlaceTower} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g} {a b d : Vec g}
variable {F : GField}

private def compose {L N O : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice N] [Ranked N] [CutOK N]
    [CompleteLattice O] [Ranked O] [CutOK O]
    (f : RankHom L N) (hf : 0 < f.scale)
    (D : ScorePair N O) : ScorePair L O where
  ratio := D.ratio * f.scale
  pos := mul_pos D.pos hf
  rel x y := D.rel (f.mapScore x) y
  const a := by rw [f.mapScore_constant]; exact D.const a
  shift_rel h t := by rw [f.mapScore_addConst]; exact h.shift t
  scale_rel h t := by rw [f.mapScore_scale]; exact h.scale t
  sup_rel h h' := by rw [f.mapScore_sup]; exact h.sup h'
  rank_gt h t := by rw [(h.gt t).rk,f.gt_mapScore,f.rk_apply,mul_assoc]
  bounded_left h := by
    obtain ⟨a,b,h₁,h₂⟩ := h.bounded.1
    exact ⟨a,b, (f.mapScore_le_mapScore_iff _ _ hf).mp (by rwa [f.mapScore_constant]),
      (f.mapScore_le_mapScore_iff _ _ hf).mp (by rwa [f.mapScore_constant])⟩

-- generalized cone series pooling: score nonnegative with finite join
lemma mate_pool {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : ScorePair (Cut M W a F) L} (hc : HasCones D)

    {P : Mark g} (hp : Over F P) {v : Vec g} (hv : 0 ≤ v)
    (s : Finset F.G) (I : Band) (h : ℝ) :
    ∃ x y, D.rel x y ∧ 0 ≤ x ∧ ∀ t, 0 ≤ t →
      x.gt t = s.sup (pit M W a · I P v (h-t)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,D.zero,le_rfl,fun t ht => ?_⟩
    rw [Score.zero_def,Finset.sup_empty,Score.gt]
    exact bot_unique (iSup₂_le fun _ h => by rw [Score.ge_constant, ite_eq_right (ht.trans_lt h).not_ge])
  | @insert c s _ ih =>
    obtain ⟨x,y,rel,nn,gt⟩ := ih
    obtain ⟨z,hz⟩ := hc c I P hp v hv h
    refine ⟨_,_,hz.sup rel, le_sup_of_le_right nn, fun t ht => ?_⟩
    rw [Score.gt_sup,cone_gt hv ht,gt t ht, Finset.sup_insert]

abbrev field (M : Press g τ) (W : Width g) (a : Vec g) (F : GField)
    (I : Band) (h : ℝ) :=
  Finset.univ.sup (rect M W a (F := F) · I h)

namespace Station

/-- All uncolored triangles priced by a smaller field's cones. -/
structure Scene (S : Station B M k W a)
    (D : ScorePair (Cut M W a F) S.X.Cut) : Prop where
  pos : Pos a
  ratio : D.ratio = 1 / F.d
  resonate : D.Resonant (M.ar k) _ (B.pal (τ.K k)) S.X
  cones : HasCones D
  triangle {I i p u t} (hp : Site.Over p F) (hu : 0 ≤ u) :
    D.cut (hill M W a F I i p u t) (S.tri I i p u t)
  horizontal {I h} (fit : Fits W F I h) :
    D.cut (field M W a F I h) (Tri.strip S.toHub I h)

variable [Issued M] {S : Station B M k W a}

lemma Valid.scene (hs : S.Valid) (e : F ≤ τ.K k) :
    ∃ D : ScorePair (Cut M W a F) S.X.Cut, Scene S D := by
  obtain ⟨A⟩ := (power M).amp e
  let rep := A.copy (axes a) W
  let f := (rep.map (M.ar k).gen).up
  have card : (F.d : ℝ) * f.scale = (τ.K k).d := by
    rw [Series.scale]
    exact_mod_cast A.card
  have df := d_pos F
  have dk := d_pos (τ.K k)
  have hf : 0 < f.scale := by nlinarith
  let D := compose f hf S.D
  have cones : HasCones D := by
    intro c I P hp v hv h
    obtain ⟨x,y,r,n,gt⟩ := mate_pool hs.cones (P := P) (fun i => (hp i).mono e) hv (fiber e c) I h
    have eq : f.mapScore (cone M W a c I P v h) = x := by
      apply Score.ext_gt; intro t
      rw [RankHom.gt_mapScore]
      rcases lt_or_ge t 0 with lt|ge
      · rw [gt_full cone_nonneg lt, gt_full n lt,map_top]
      rw [cone_gt hv ge,gt t ge, Finset.sup_eq_iSup]
      have m := up_pit (a:=a) (W:=W) (I:=I) (h:=h-t) (c:=c) A hp v
      rw [← coe_fiber] at m
      exact m
    rw [← eq] at r
    exact ⟨y,r⟩
  have amp {x y} (h : D.cut x y) : S.D.cut (f x) y := by
    obtain ⟨_,_,r,rfl,rfl⟩ := h
    exact ⟨_,_,r,RankHom.gt_mapScore ..,rfl⟩
  have cut {x y} (h : ∃ z, D.cut x z) (u : S.D.cut (f x) y) : D.cut x y := by
    obtain ⟨z,hz⟩ := h
    rwa [← ((amp hz).eq u).mp rfl]
  have ratio : D.ratio = S.D.ratio * f.scale := rfl
  refine ⟨D,hs.pos,?_,⟨?_,?_⟩,cones,?_,?_⟩
  · rw [ratio,hs.ratio,← card]
    field_simp
  · intro x y h
    obtain ⟨n,q⟩ := hs.resonate.costs (amp h)
    have eq : (M.ar k).d _ (f x) = (f.scale : EReal) * (M.ar k).d _ x := by
      rw [rep.d_up (M.ar k), Series.scale,EReal.nsmul_eq_mul]
      norm_cast
    rw [eq] at n q
    rw [ratio,q,EReal.coe_mul,mul_assoc]
    exact ⟨fun z => n (by rw [z,EReal.mul_bot_of_pos (EReal.coe_pos.mpr hf)]),rfl⟩
  · intro v x y u z h nn r
    have map := f.mapScore_mono nn
    rw [RankHom.mapScore_zero] at map
    rw [hs.resonate.bills v h map (amp r),rep.bill_up (M.ar k) v h.bounded.1,
      ratio,Series.scale,mul_assoc]
  · intro I i p u t hp hu
    have over := flag_over (i := i) (Apple.over_site.mpr hp)
    have eq : f (hill M W a F I i p u t) = hill M W a (τ.K k) I i p u t := by
      simp only [hill,mound,show f = up A from rfl, RankHom.map_iSup, up_pit A over]
      exact le_antisymm
        (iSup_le fun _ => iSup₂_le fun d _ => le_iSup_of_le d le_rfl)
        (iSup_le fun d => le_iSup_of_le (GField.res e d) (le_iSup₂_of_le d rfl le_rfl))
    apply cut
    · rw [hill, ← Finset.sup_univ_eq_iSup]
      exact mate_sup fun _ _ => cones.pit_cut over (Pi.single_nonneg.mpr hu)
    · rw [eq]
      exact hs.triangle (hp.mono e) hu ..
  · intro I h fit
    rw [Tri.strip]
    split
    next =>
      apply cut
      · apply mate_sup
        intro c _
        have hp : Over F (fun _ : Fin g => Apple.origin) := fun _ => Apple.over_origin
        rw [← pit_rect hp hs.pos fit]
        exact cones.pit_cut hp le_rfl
      rw [field,rect_group]
      change S.D.cut (up A _) _
      rw [up, Deck.slot, A.refine_slot braid_step,refine_braid,Finset.coe_univ]
      rw [Tri.box,← hs.covers bot_le]
      rw [show finer e Set.univ = Set.univ from rfl]

      exact hs.slot braid_step
    next n =>
      simpa [field,rect_bot (not_lt.mp n)] using D.bot

end Station

/-- Universal cap for a bundle occupying all colors. -/
def ceiling (W : Width g) (I : Band) := W.w / I.len

variable {I J : Band} {p : Site} {u t : ℝ} {A : Shape} {i : Fin g} {c : F.G}

lemma ceiling_pos : 0 ≤ ceiling W I :=
  div_nonneg W.nonneg I.len_pos.le

lemma ceiling_bundle : Bundle W (Finset.univ : Finset F.G) I (ceiling W I) := by
  rw [Bundle,braid_mass,max_eq_left ceiling_pos,ceiling,
    div_mul_cancel₀ _ I.len_pos.ne',Finset.coe_univ,Set.ncard_univ]
  have := d_pos F
  rw [F.card_G]
  exact le_of_eq (by field_simp)

lemma ceiling_fit : Fits W F I (ceiling W I) := ceiling_bundle.fits Finset.univ_nonempty

lemma overhead_nn {j : ℕ} : 0 ≤ Tri.overhead A j p :=
  mul_nonneg (A.cast_pos _).le (add_nonneg p.height_nonneg zero_le_one)

lemma below_ceiling {j} (h : Tri.Fits F A W.w I j p u t) : u*t ≤ ceiling W I := by
  apply (le_div_iff₀ I.len_pos).mpr
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) I.len_pos.le).trans
    ((le_add_of_nonneg_right overhead_nn).trans h.wide.le)

variable [Issued M]

lemma mound_bound (hu : 0 ≤ u) :
    mound M W a c I i p u t ≤ rect M W a c I (u*t) :=
  low_rect (drop_cone (Pi.single_nonneg.mpr hu))

namespace Station.Scene

open Langlands

variable {S : Station B M k W a} {D : ScorePair (Cut M W a F) S.X.Cut}

lemma bound (s : Scene S D) (h : Tri.Fits F A W.w I i p u t) :
    S.tri I i p u t ≤ Tri.strip S.toHub I (u*t) := by
  apply ((s.triangle (i:=i) h.over h.pos.le).le (s.horizontal
    (ceiling_fit.mono (below_ceiling h)))).mp
  rw [hill,field,Finset.sup_univ_eq_iSup]
  exact iSup_mono fun _ => mound_bound h.pos.le

lemma band (s : Scene S D) (h : Tri.Fits F A W.w I i p u t) (le : I ≤ J) :
    S.tri I i p u t ≤ S.tri J i p u t := by
  apply ((s.triangle (i:=i) h.over h.pos.le).le (s.triangle h.over h.pos.le)).mp
  exact iSup_mono fun _ => pit_le.mpr fun _ d _ e lt =>
    (tile_base le le_rfl).trans (tile_le_pit d e lt)

omit [Issued M] in
private lemma region_transfer {x y z x' y' z'}
    (p : D.cut x x') (q : D.cut y y') (r : D.cut z z')
    (le : (x ⊔ z) ⊓ (y ⊔ z) ≤ z) :
    x' ⊓ y' ≤ z' := by
  apply le_trans (inf_le_inf le_sup_left le_sup_left)
  suffices z' = (x' ⊔ z') ⊓ (y' ⊔ z') from this.ge
  apply eq_rank (le_inf le_sup_right le_sup_right)
  rw [r.rk,(p.sup r).rk_inf (q.sup r), le.antisymm (le_inf le_sup_right le_sup_right)]

private def stack (M : Press g τ) (W : Width g) (a : Vec g)
    (F : GField) (I : Band) (P : Mark g) (f : Vec g → ℝ) :=
  Finset.univ.sup (low M W a (F:=F) · I P f)

variable {P : Mark g} {f f' : Vec g → ℝ}

omit [Issued M] in
private lemma stack_sup :
    stack M W a F I P f ⊔ stack M W a F I P f' =
      stack M W a F I P (f ⊔ f') := by
  simp [stack,low_sup,Finset.sup_univ_eq_iSup, iSup_sup_eq]

private lemma stack_inf (ha : Pos a) (hp : Over F P)
    (d : Drop a (ceiling W I) f) (d' : Drop a (ceiling W I) f') :
    stack M W a F I P f ⊓ stack M W a F I P f' =
      stack M W a F I P (f ⊓ f') := by
  unfold stack
  rw [ceiling_bundle.indep.inf_sup_sup (fun _ _ => low_rect d) (fun _ _ => low_rect d')]
  simp [low_inf ha hp ceiling_fit d d']

omit [Issued M] in
private lemma hill_eq :
    hill M W a F I i p u t =
      stack M W a F I (flag i p.apple) (coneFn (Pi.single i u) (u*t)) := by
  rw [hill,stack,Finset.sup_univ_eq_iSup]
  rfl

private lemma field_eq (ha : Pos a) (hp : Over F P) (le : u ≤ ceiling W I) :
    field M W a F I u = stack M W a F I P (coneFn 0 u) :=
  Finset.sup_congr rfl fun _ _ => (pit_rect hp ha (ceiling_fit.mono le)).symm

lemma region (s : Scene S D) {u' t' v v'} (h : Tri.Fits F A W.w I i p u t)
    (h' : Tri.Fits F A W.w I i p u' t') (b : v * I.len < W.w) (b' : v' * I.len < W.w)
    (reg : ∀ z y : ℝ, 0 < z → z < v → 0 ≤ y → z < u*(t-y) →
      z < v' ∨ z < u'*(t'-y)) :
    S.tri I i p u t ⊓ Tri.strip S.toHub I v ≤
      S.tri I i p u' t' ⊔ Tri.strip S.toHub I v' := by
  have l : v ≤ ceiling W I := (le_div_iff₀ I.len_pos).mpr b.le
  have l' : v' ≤ ceiling W I := (le_div_iff₀ I.len_pos).mpr b'.le
  apply region_transfer (s.triangle (i:=i) h.over h.pos.le)
    (s.horizontal (ceiling_fit.mono l)) ((s.triangle h.over h'.pos.le).sup
      (s.horizontal (ceiling_fit.mono l')))
  have hp := flag_over (i:=i) (Apple.over_site.mpr h.over)
  have dz := ((drop_cone (a:=a) (Pi.single_nonneg.mpr h'.pos.le) (k:=Pi.single i u')).mono
    (below_ceiling h')).sup ((drop_cone le_rfl).mono l')
  rw [hill_eq,hill_eq,field_eq s.pos hp l,field_eq s.pos hp l',
    stack_sup,stack_sup,stack_sup,stack_inf s.pos hp
      (((drop_cone (Pi.single_nonneg.mpr h.pos.le)).mono (below_ceiling h)).sup dz)
      (((drop_cone le_rfl).mono l).sup dz)]
  apply Finset.sup_mono_fun
  intro c _
  apply low_le.mpr
  intro y d z hz lt
  apply tile_le_low d hz
  simp only [Pi.inf_apply,Pi.sup_apply,coneFn,single_dotProduct,zero_dotProduct,sub_zero,
    ← mul_sub, lt_sup_iff, lt_inf_iff] at lt ⊢
  rcases lt with ⟨e|m,n⟩
  · rcases n with n|n
    · exact (reg _ _ hz n (d.pos i).le e).symm
    · exact n
  · exact m

end Station.Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
