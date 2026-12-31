module
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Crop

/-! # Endpoint faces generate arbitrary projection kernels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

abbrev Face (g) := Fin g × Bool

namespace Face

def tip (s : Face g) : Apple := if s.2 then .infinity else .origin
lemma over (s : Face g) : s.tip.Over F := by cases s; unfold tip; split <;> simp

variable (s : Face g) {x : ℝ}

def bite (ha : Pos a) (hx : 0 ≤ x) (lt : x < a s.1) :
    Crop a (notch a s.1 (a s.1 - x)) where
  l := notch 0 s.1 (if s.2 then 0 else x)
  nn j := by
    by_cases e : j=s.1 <;> simp [e,notch]
    exact ite_nonneg le_rfl hx
  le j := by
    by_cases e : j=s.1 <;> simp [e,notch]
    split <;> linarith
  pos := notch_pos ha (sub_pos.mpr lt)

end Face

namespace Crop
variable {b d : Vec g} (J : Crop a b)

def edge (s : Face g) :=
  if s.2 then a s.1 - (J.l s.1 + b s.1) else J.l s.1

lemma edge_nn (s) : 0 ≤ J.edge s :=
  ite_nonneg (sub_nonneg.mpr (J.le s.1)) (J.nn s.1)

lemma edge_sum (i) : J.edge (i,false) + b i + J.edge (i,true) = a i := by
  simp [edge]

lemma edge_lt (s) : J.edge s < a s.1 := by
  rcases s with ⟨i,_|_⟩ <;> change _ < a i <;>
    linarith [J.edge_nn (i,false),J.edge_nn (i,true),J.pos i,J.edge_sum i]

lemma edge_loss (s) : J.loss (flag s.1 s.tip) s.1 = J.edge s := by
  rcases s with ⟨i,_|_⟩ <;> simp [loss,edge,flag, Face.tip,tollAt]

lemma through (K : Crop a d) (e : K.edge ≤ J.edge) :
    ∃ L : Crop d b, J.l = K.l + L.l ∧ ∀ s, L.edge s = J.edge s - K.edge s := by
  have nn : 0 ≤ J.l - K.l :=
    sub_nonneg.mpr (fun i => e (i,false))
  have le : J.l - K.l + b ≤ d := by
    intro i
    change J.l i - K.l i + b i ≤ d i
    have h := e (i,true)
    simp [edge] at h
    linarith
  refine ⟨⟨_,nn,le,J.pos⟩, (add_sub_cancel ..).symm,?_⟩
  rintro ⟨i,_|_⟩
  · rfl
  simp [edge]; ring

lemma edge_bite (s : Face g) {x} (ha : Pos a) (hx : 0 ≤ x) (lt : x < a s.1)
    (t : Face g) :
    (s.bite ha hx lt).edge t = if t=s then x else 0 := by
  rcases s with ⟨i,l⟩
  rcases t with ⟨j,k⟩
  by_cases h : j=i
  · subst j; cases k <;> cases l <;> simp [edge,Face.bite,notch]
  simp [edge,Face.bite,notch,h]

variable [BoxBranchAPI] [Powered M]

lemma strip_ker (s : Face g) (e : Fits W F I h) :
    strip M W a c I h s.1 s.tip (J.edge s) ≤ (M.gen.map (J.wire F W)).ker := by
  rw [← Mor.pull_bot, ← Mor.push_le_iff,strip]
  rcases lt_or_ge 0 (J.edge s) with pos|nn
  · rw [J.project_tile (flag_over s.over)
      ⟨notch_pos J.bigger pos, notch_le (J.edge_lt s).le⟩ e, tile_empty]
    intro ok; have t := ok s.1
    simp [trim, notch,edge_loss] at t
  · rw [tile_empty, Mor.push_bot]
    intro ok
    exact nn.not_gt (by simpa [notch] using ok s.1)

lemma strip_project (s : Face g) (zero : J.edge s = 0) {x} (hx : x ≤ b s.1)
    (e : Fits W F I h) :
    (M.gen.map (J.wire F W)).push (strip M W a c I h s.1 s.tip x) =
      strip M W b c I h s.1 s.tip x := by
  unfold strip
  rcases le_or_gt x 0 with nn|pos
  · rw [tile_empty,tile_empty,Mor.push_bot]
    all_goals intro ok; exact nn.not_gt (by simpa [notch] using ok s.1)
  have le : x ≤ a s.1 :=
    hx.trans ((le_add_of_nonneg_left (J.nn s.1)).trans (J.le s.1))
  rw [J.project_tile (flag_over s.over)
    ⟨notch_pos J.bigger pos, notch_le le⟩ e]
  congr 1; ext j
  by_cases je : j = s.1
  · subst j; simp [trim,notch,edge_loss,zero,hx]
  simp [trim,notch,je]
  exact le_sub_iff_add_le'.mpr ((J.loss_bounds _).2 j)

omit [BoxBranchAPI] [Powered M] in
lemma kernel_mass :
    rk (M.gen.map (J.wire F W)).ker = (area a - area b) * F.d * W.w := by
  have e := rk_push_add (M.gen.map (J.wire F W)) ⊤
  rw [Mor.push_top,J.wire_epi.range, total_rank,total_rank,top_inf_eq] at e
  linarith

lemma bite_eq (s : Face g) {x} (ha : Pos a) (hx : 0 ≤ x) (lt : x < a s.1)
    (hh : 0 ≤ h) (mass : h * I.len = W.w * F.d) :
    strip M W a c I h s.1 s.tip x =
      (M.gen.map ((s.bite ha hx lt).wire F W)).ker := by
  have e : Fits W F I h := mass.le
  have le := (s.bite ha hx lt).strip_ker (c:=c) (M:=M) s e
  rw [edge_bite, ite_eq_left rfl] at le
  refine eq_rank le ?_
  rw [strip_rank ha s.over e hx lt.le,rect_rank e,kernel_mass,
    max_eq_left hh,mass,area_notch ha (sub_nonneg.mpr lt.le),
    sub_div,div_self (ha s.1).ne']
  exact le_of_eq (by ring)

lemma kernel_eq (hh : 0 ≤ h) (mass : h * I.len = W.w * F.d) :
    (⨆ s : Face g, strip M W a c I h s.1 s.tip (J.edge s)) =
      (M.gen.map (J.wire F W)).ker := by
  have e : Fits W F I h := mass.le
  apply le_antisymm (iSup_le fun s => J.strip_ker s e)
  suffices ∀ (S : Finset (Face g)), (∀ s ∉ S, J.edge s = 0) →
      (M.gen.map (J.wire F W)).ker ≤ ⨆ s : Face g, strip M W a c I h s.1 s.tip (J.edge s) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing a with
  | empty =>
    intro hs
    simp only [Finset.notMem_empty,not_false_eq_true,true_implies] at hs
    have ab : a = b := funext fun i => by simpa [hs] using (J.edge_sum i).symm
    subst a
    have z : J.l = 0 := funext fun i => hs (i,false)
    rw [J.wire_id z,M.gen.map_aid]; simp
  | @insert s S _ ih =>
    intro hs
    let K := s.bite J.bigger (J.edge_nn s) (J.edge_lt s)
    have ek (t) : K.edge t = if t=s then J.edge s else 0 := edge_bite ..
    obtain ⟨L,eq,el⟩ := J.through K (by
      intro t
      rw [ek]
      split
      · subst t; exact le_rfl
      exact J.edge_nn t)
    let X := ⨆ t : Face g, strip M W a c I h t.1 t.tip (J.edge t)
    let f := M.gen.map (K.wire F W)
    have fker : f.ker ≤ X := le_iSup_of_le s (bite_eq s J.bigger _ _ hh mass).ge
    rw [← K.wire_comp L J eq,M.gen.map_seq, Mor.ker_seq]
    suffices (M.gen.map (L.wire F W)).ker ≤ f.push X from
      (f.pull_mono this).trans (by rw [Mor.pull_push]; exact sup_le le_rfl fker)
    have z : L.edge s = 0 := by rw [el,ek,ite_eq_left rfl,sub_self]
    apply le_trans (ih L fun t nt => by
      by_cases ne : t=s
      · exact ne.symm ▸ z
      rw [el,ek, ite_eq_right ne,sub_zero, hs]; simp [ne,nt])
    refine iSup_le fun t => ?_
    by_cases ne : t=s
    · subst t; rw [z, strip,tile_empty]
      · exact bot_le
      intro p; have := p s.1; simp [notch] at this
    have zk : K.edge t = 0 := by rw [ek, ite_eq_right ne]
    have le : L.edge t = J.edge t := by rw [el,zk,sub_zero]
    rw [← K.strip_project t zk (L.edge_lt t).le e, le]
    exact f.push_mono (le_iSup_of_le t le_rfl)

end Crop


structure SplitBand (I J K : Band) : Prop where
  lower : J.lo = I.lo
  tie : J.hi = K.lo
  upper : K.hi = I.hi

lemma bisect (I : Band) : ∃ J K, SplitBand I J K ∧ J.len = I.len/2 ∧ K.len = I.len/2 := by
  have := I.lt
  have := I.short
  let m := (I.lo+I.hi)/2
  refine ⟨⟨I.lo,m,by unfold m; linarith,by unfold m; linarith⟩,
    ⟨m,I.hi,by unfold m; linarith,by unfold m; linarith⟩,⟨rfl,rfl,rfl⟩,?_⟩
  simp only [FBand.len,m]; constructor <;> ring

lemma band_induct {p : Band → Prop} {δ : ℝ} (hδ : 0 < δ)
    (base : ∀ I, I.len ≤ δ → p I)
    (step : ∀ I J K, SplitBand I J K → p J → p K → p I) (I : Band) : p I := by
  obtain ⟨n,e⟩ := pow_unbounded_of_one_lt (I.len/δ) (by norm_num : (1:ℝ)<2)
  have l := ((div_lt_iff₀ hδ).mp e).le
  clear e
  induction n generalizing I with
  | zero => exact base I (by simpa using l)
  | succ n ih =>
    obtain ⟨J,K,h,a,b⟩ := bisect I
    rw [pow_succ] at l
    exact step I J K h (ih _ (by rw [a]; linarith)) (ih _ (by rw [b]; linarith))

lemma fit_induct {p : Band → Prop} (hw : 0 < W.w)
    (base : ∀ I, Fits W F I h → p I)
    (step : ∀ I J K, SplitBand I J K → p J → p K → p I) (I : Band) : p I := by
  rcases le_or_gt h 0 with nn|pos
  · exact base I (fits_zero.mono nn)
  exact band_induct (div_pos (mul_pos hw (by exact_mod_cast F.d_pos : 0 < (F.d:ℝ))) pos)
    (fun J e => base J ((le_div_iff₀' pos).mp e)) step I

variable {J K : Band}

lemma profile_split (s : SplitBand I J K) :
    profile c I h = profile c J h ⊔ profile c K h := by
  have ji : J ≤ I := ⟨s.lower.ge, by rw [s.tie,← s.upper]; exact K.lt.le⟩
  have ki : K ≤ I := ⟨by rw [← s.tie,← s.lower]; exact J.lt.le, s.upper.le⟩
  refine le_antisymm ?_ (sup_le (profile_mono ji le_rfl) (profile_mono ki le_rfl))
  intro z
  change _ ≤ max (profile c J h z) (profile c K h z)
  unfold profile Profile.colored
  by_cases hz : z ∈ TimeGroup.rect I.lo I.hi {c}
  · rw [Profile.bar_mem _ _ hz]
    obtain ⟨⟨lo,hi⟩,hc⟩ := TimeGroup.mem_rect.mp hz
    rcases le_or_gt _ J.hi with jl|kl
    · refine le_max_of_le_left (Profile.bar_mem _ _ (TimeGroup.mem_rect.mpr ?_)).ge
      exact ⟨⟨s.lower.trans_lt lo,jl⟩, hc⟩
    · refine le_max_of_le_right (Profile.bar_mem _ _ (TimeGroup.mem_rect.mpr ?_)).ge
      exact ⟨⟨s.tie.symm.trans_lt kl,hi.trans s.upper.ge⟩,hc⟩
  · rw [Profile.bar_notMem _ _ hz]
    exact le_max_of_le_left (Profile.nonneg _ _)

variable [Powered M] {y k : Vec g}

lemma tile_split (s : SplitBand I J K) :
    tile M W a c I P h y = tile M W a c J P h y ⊔ tile M W a c K P h y := by
  unfold tile
  split
  · rw [profile_split s,span_sup profile_step profile_step]
  · simp

lemma low_split {f} (s : SplitBand I J K) :
    low M W a c I P f = low M W a c J P f ⊔ low M W a c K P f := by
  simp_rw [low,tile_split s,iSup_sup_eq]

lemma pit_split (s : SplitBand I J K) :
    pit M W a c I P k h = pit M W a c J P k h ⊔ pit M W a c K P k h :=
  low_split s


omit [Powered M] in
lemma gt_full {L : Type} [CompleteLattice L] {x : Score L} (hx : 0 ≤ x)
    {t : ℝ} (ht : t < 0) : x.gt t = ⊤ := by
  apply top_unique
  apply le_trans _ (x.ge_le_gt ht)
  simpa [Score.zero_def] using hx 0

lemma cone_split (hk : 0 ≤ k) (s : SplitBand I J K) :
    cone M W a c I P k h = cone M W a c J P k h ⊔ cone M W a c K P k h := by
  apply Score.ext_gt; intro t
  rw [Score.gt_sup]
  rcases lt_or_ge t 0 with lt|ge
  · rw [gt_full cone_nonneg lt, gt_full cone_nonneg lt,top_sup_eq]
  · rw [cone_gt hk ge, cone_gt hk ge, cone_gt hk ge,pit_split s]

variable [BoxBranchAPI]

lemma Crop.project_pit' {b} (L : Crop a b)
    (hp : Over F P) (hw : 0 < W.w) (hk : 0 ≤ k) :
    (M.gen.map (L.wire F W)).push (pit M W a c I P k h) =
      pit M W b c I P k (h - k ⬝ᵥ L.loss P) := by
  induction I using fit_induct hw (F:=F) (h:=h) with
  | base I e => exact L.project_pit hp e hk
  | step I J K s j k => rw [pit_split s,Mor.push_sup,j,k,pit_split s]


section
omit [BoxBranchAPI]

omit [Powered M] in
lemma strip_zero {i : Fin g} {x : ℝ} {p : Apple} (hx : x ≤ 0) :
    strip M W a c I h i p x = ⊥ := by
  rw [strip,tile_empty]
  intro ok; exact hx.not_gt (by simpa [notch] using ok i)

lemma strip_rank' {i : Fin g} {x : ℝ} {p : Apple}
    (ha : Pos a) (hp : p.Over F) (e : Fits W F I h) (le : x ≤ a i) :
    rk (strip M W a c I h i p x) = rk (rect M W a c I h) * (max x 0 / a i) := by
  rcases le_total x 0 with hx|hx
  · rw [strip_zero hx,max_eq_right hx,zero_div,mul_zero,Sb.rk_bot]
  · rw [strip_rank ha hp e hx le,max_eq_left hx]

def pane (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G)
    (I : Band) (h : ℝ) (s : Face g) (d : ℝ) : Score (Cut M W a F) :=
  Score.ofPositive (fun t => strip M W a c I h s.1 s.tip (d-t))

variable {s : Face g} {d t : ℝ}

omit [Powered M] in
lemma pane_nn : 0 ≤ pane M W a c I h s d := Score.ofPositive_nonneg

open Filter Set

omit [Powered M] in
lemma pane_range (hd : 0 ≤ d) : (pane M W a c I h s d).InRange 0 d :=
  Score.ofPositive_range hd (fun _ lt => strip_zero (sub_nonpos.mpr lt.le))

lemma pane_gt (ha : Pos a) (e : Fits W F I h) (le : d ≤ a s.1) (ht : 0 ≤ t) :
    (pane M W a c I h s d).gt t = strip M W a c I h s.1 s.tip (d-t) := by
  have cap {x} (hx : 0 ≤ x) : d-x ≤ a s.1 := (sub_le_self _ hx).trans le
  unfold pane
  apply Score.gt_ofPositive_eq _ _ ht
  · have f : Continuous (fun x => rk (rect M W a c I h) * (max (d-x) 0 / a s.1)) := by
      fun_prop
    exact f.continuousWithinAt.congr
      (fun x hx => strip_rank' ha s.over e (cap (ht.trans (le_of_lt hx))))
      (strip_rank' ha s.over e (cap ht))
  · exact (eventually_ge_atTop d).mono fun _ hx => strip_zero (sub_nonpos.mpr hx)
  · exact fun _ hx _ _ hxy => strip_mono s.over e (by gcongr) (cap hx)

end

/-- Prefix scores can be generated as small-cost uniform limits from
below by full (possibly subdivided) cones. -/
lemma pane_cone {s : Face g} {d q : ℝ}
    (ha : Pos a) (hh : 0 ≤ h) (mass : h * I.len = W.w * F.d) (hw : 0 < W.w)
    (lt : d < a s.1) (hq : 0 < q) :
    let x := pane M W a c I h s d
    let y := (cone M W a c I (flag s.1 s.tip) (Pi.single s.1 q) (q*d)).scale (1/q)
    y ≤ x ∧ x ≤ y.addConst (h/q) := by
  intro x y
  have qe : 0 < 1/q := by positivity
  have k : 0 ≤ (Pi.single s.1 q : Vec g) := fun _ => by
    rw [Pi.single_apply]; exact ite_nonneg hq.le le_rfl
  have p := flag_over (i:=s.1) (s.over (F:=F))
  constructor
  · apply Score.le_iff_gt.mpr; intro t
    rcases lt_or_ge t 0 with l|n
    · rw [show x.gt t = ⊤ from gt_full pane_nn l]; exact le_top
    unfold x y
    rw [pane_gt ha mass.le lt.le n,Score.gt_scale _ qe, cone_gt k (by positivity),
      show q*d - t/(1/q) = q*(d-t) by field_simp]
    rcases lt_or_ge (d-t) 0 with z|z
    · rw [pit_bot k (mul_nonpos_of_nonneg_of_nonpos hq.le z.le)]; exact bot_le
    rw [Crop.bite_eq s ha z (by linarith) hh mass, ← Mor.pull_bot, ← Mor.push_le_iff,
        Crop.project_pit' _ p hw k, single_dotProduct, Crop.edge_loss,
        Crop.edge_bite, ite_eq_left rfl, sub_self,pit_bot k le_rfl]
  · apply Score.le_iff_gt.mpr; intro t
    unfold y
    rw [Score.gt_addConst,Score.gt_scale _ qe]
    rcases lt_or_ge (t-h/q) 0 with l|n
    · rw [gt_full cone_nonneg (div_neg_of_neg_of_pos l qe)]
      exact le_top
    have nt := (div_nonneg hh hq.le).trans (sub_nonneg.mp n)
    unfold x
    rw [pane_gt ha mass.le lt.le nt,cone_gt k (by positivity)]
    rcases le_or_gt (d-t) 0 with z|z
    · rw [strip_zero z]; exact bot_le
    rw [strip,pit]
    refine tile_closed p mass.le ⟨notch_pos ha z,notch_le (by linarith)⟩ ?_
    rw [single_dotProduct,notch, Function.update_self]
    exact le_of_eq (by field_simp;ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
