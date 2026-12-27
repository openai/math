module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Board

/-!
# Thom orientation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Character CategoryTheory

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} (T : Dia (Bfun R r))

abbrev horiz : T.map (HT k a ha r) ⟶ᵈ T.map (QT k a ha r) :=
  T.nat (hypT k a ha r)

abbrev lamp := (space k a ha (T.map (VI.gl R r))).restrict a ha

abbrev lampView : Dia.ConeView (horiz k a ha T) (lamp k a ha T) :=
  (pair k a ha (T.map (VI.gl R r))).view.map (QP.restrictFunctor a ha)

abbrev porch := (rank_V k a ha r).classifiesBalcony (classifiesH k a ha r) T
abbrev roof := (rank_E k a ha r).classifiesBalcony (classifiesQ k a ha r) T

local notation "BT₀" => BT k a ha r
local notation "QT₀" => QT k a ha r
local notation "p₀" => porch k a ha T
local notation "q₀" => roof k a ha T
local notation "i₀" => Dia.Hom.m (horiz k a ha T)
local notation "u₀" => T.mStep (secT k a ha r)
local notation "v₀" => lampView k a ha T

/-- Corrected top power on the larger projective bundle. -/
def label : M (T.map QT₀) (T.map BT₀) :=
  (q₀).cap (p₀).cAsk r

/-- Fundamental push (top coefficient insertion). -/
abbrev trunk : M (T.map BT₀) (lamp k a ha T) :=
  (q₀).β (Fin.last r) ≫ᵐ (v₀).ι.m

local notation "τ₀" => trunk k a ha T

lemma horiz_base : i₀ ≫ᵐ (q₀).π = (p₀).π :=
  (T.step_comp _ _).symm.trans (congrArg T.mStep (hypT_bQT ..))

lemma horiz_sync : (i₀).Sync (p₀).h (q₀).h :=
  (classifiesH k a ha r).line.c_step (classifiesQ k a ha r).line _
    (isoHyp k a ha r).symm _

lemma attach_horiz :
    (τ₀).IsIso ∧ (v₀).ι.m ≫ᵐ (τ₀).inv = label k a ha T := by
  refine attach (p₀).pb (q₀).pb v₀ ?_ ?_ ((p₀).cap_top _) ((q₀).pure_β _)
  · intro j
    change i₀ ≫ᵐ ((q₀).h ^ j.val) ≫ᵐ _ = _
    rw [((horiz_sync k a ha T).pow _).after,horiz_base]
    rfl
  · have b : (i₀).Moves (M.id _) (p₀).π (q₀).π := by rw [Moves,horiz_base,comp_id]
    have e : (M.id _).Sync (p₀).cAsk (p₀).cAsk := by rw [Sync,Moves,id_comp,comp_id]
    rw [label,(Balcony.cap_mix b (horiz_sync k a ha T) (Deg.id _)
      (horiz k a ha T).pure_m.weight e r).eq,(p₀).cap_self,zero_comp]

lemma trunk_pure : (τ₀).Pure (-(2*(r:ℤ))) (-r) :=
  ((q₀).pure_β _).comp₀ (v₀).ι.pure_m

lemma flip_pure : (τ₀).inv.Pure (2*r) r :=
  (trunk_pure k a ha T).inv.rez (by ext <;> simp)

lemma cAsk_porch : (p₀).cAsk = (rank_V k a ha r).cAsk T :=
  VRep.Rank.classifies_cAsk ..

lemma seat : (q₀).Seat ((rank_L k a ha r).c T) u₀ :=
  VRep.Rank.classifies_seat _ _ _ _ (secT_bQT ..) (isoSec k a ha r).symm _

lemma seat_label :
    u₀ ≫ᵐ label k a ha T =
      (((rank_L k a ha r).c T).helix ≫ᵐ (rank_V k a ha r).cAsk T).wt r := by
  rw [label,cAsk_porch]
  exact (seat k a ha T).cap (T.pure_step _).weight
    ((rank_L k a ha r).pure_c T).nilpotent₂ _ _

variable {T}

lemma label_nat {U} (f : U ⟶ᵈ T) :
    (f.map QT₀).m.Moves (f.map BT₀).m (label k a ha U) (label k a ha T) :=
  let p := (rank_V k a ha r).classifies_nat (classifiesH k a ha r) f
  let q := (rank_E k a ha r).classifies_nat (classifiesQ k a ha r) f
  Balcony.cap_mix q.base q.twist (f.map _).pure_m.weight (f.map _).pure_m.weight p.cAsk _

lemma label_vertex (i : Bfun R r) :
    label k a ha (Dia.of i) ≫ᵐ M.top (B' k a ha) =
      M.of (q' k a ha r) ≫ᵐ Space.slice (r+(k+1)) r := by
  have free : (rank_V k a ha r).cAsk (Dia.of i) = 1 :=
    ((rank_V k a ha r).pre ((Functor.const _).obj i)).cAsk_free Dia.click
      ((V k a ha r).fixedPre i)
  rw [label,cAsk_porch,free,Balcony.cap_one,M.assoc]
  change (((classifiesQ k a ha r).line i).c ^ r) ≫ᵐ
    M.of ((bQT k a ha r).app i) ≫ᵐ M.top _ = _
  rw [of_top,pow_of_ps ((classifiesQ k a ha r).line i) (q' k a ha r)
    (VB.pullIso (isoQ0 k r) ((Q0 k r).restrictCounit a ha)),mult_comp_top]

lemma q_crest_ne (r : ℕ) (h : PathConnectedSpace ((QP.spec a ha).pt archQ)) :
    (q' k a ha r).BQ (Space.slice (r+(k+1)) r).eval ≠ 0 := by
  rw [← pull_of, ← eval_comp, ← label_vertex k a ha (SingleObj.star _), eval_comp,eval_top]
  refine split_ne_zero (g := (roof k a ha _).β (Fin.last r)) ?_ (bottom_B k a ha h).ne
  exact Balcony.cap_top ..

variable (p : Tip T)

/-- Absolute Thom class. -/
abbrev torch : M (lamp k a ha T) point := (τ₀).inv ≫ᵐ p.coda.outro BT₀

lemma torch_pure : (torch k a ha p).Pure (2*r) r :=
  (flip_pure k a ha T).comp₀ (p.coda.pure_outro _)

private lemma tag :
    (p.coda.atObj (B' k a ha)).m ≫ᵐ M.top _ = p.coda.outro BT₀ := by
  rw [M.top,← M.m_ofHom, ← Dia.Hom.m_post, Dia.Coda.atObj_natural]
  rfl

lemma torch_line (h : PathConnectedSpace ((QP.spec a ha).pt archQ)) :
    Bottom (2*r) (torch k a ha p).eval := by
  rw [torch,← tag,eval_comp,eval_comp,eval_top]
  exact ((bottom_B k a ha h).tip p _).via_inv (attach_horiz k a ha T).1
    (by simp) (trunk_pure k a ha T)

lemma torch_vertex :
    (p.into.map QT₀).m ≫ᵐ (v₀).ι.m ≫ᵐ torch k a ha p =
      M.of (q' k a ha r) ≫ᵐ Space.slice (r+(k+1)) r := by
  rw [torch, ← assoc (v₀).ι.m,(attach_horiz k a ha T).2,
      (label_nat k a ha p.into).after, ← tag]
  rw [← assoc (p.into.map BT₀).m, ← Dia.Hom.m_post,p.into_coda]
  rw [Dia.Hom.m_id (Dia.of (B' k a ha)),M.id_comp (M.top (B' k a ha))]
  exact label_vertex k a ha (T.X p.cell)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
