module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomLaws
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomRep

/-! # Atom law at the limit -/

open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Sheet OAI.NumberTheory.HeckeWeil.AR Filter

private theorem grille_const {ι : Type} [UPTheory] {U : Ultrafilter ι}
    {C : Sheet} [C.Reg] [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength]
    {x y : C.Ob} {a : C.Cut} {X Y : (UP U (fun _ => C)).Ob} {A}
    (hx : UP.RepOb (fun _ => x) X)
    (hy : UP.RepOb (fun _ => y) Y)
    (ha : UP.RepCut (U := U) (fun _ => a) A)
    (h : x.Grille y a) : X.Grille Y A := by
  refine ⟨ha.le (hx.full.mul hy.full) (.of_forall fun _ => h.le), ?_⟩
  intro ε hε
  obtain ⟨v, hv, le, lt⟩ := h.approx ε hε
  have step (b) (hb : x.Grid y b) :
      ∃ B, X.Grid Y B ∧ UP.RepCut (fun _ => b) B := by
    induction hb with
    | cross hc hd =>
      have rc := (hx.fits.cut (.of_forall fun _ => hc)).rep
      have rd := (hy.fits.cut (.of_forall fun _ => hd)).rep
      exact ⟨_, .cross (rc.le hx.full (.of_forall fun _ => hc))
        (rd.le hy.full (.of_forall fun _ => hd)),
        (rc.mul hy.full).sup (hx.full.mul rd)⟩
    | inf _ _ ih ij =>
      obtain ⟨_, hs, rs⟩ := ih
      obtain ⟨_, ht, rt⟩ := ij
      exact ⟨_, .inf hs ht, rs.inf rt⟩
  obtain ⟨B, hb, rb⟩ := step v hv
  refine ⟨B, hb, ha.le rb (.of_forall fun _ => le), ?_⟩
  rw [tendsto_nhds_unique rb.len tendsto_const_nhds,
    tendsto_nhds_unique ha.len tendsto_const_nhds]
  exact lt

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} [UPTheory]
variable (r : Room W G a) [r.Atoms]

private lemma rk_plug (c p) (n : ℝ) (h : ∀ x, ((r.kit x).plug c p).rk = n) :
    (r.limit.plug c p).rk = n :=
  tendsto_nhds_unique (r.rep_plug c p).rk
    (tendsto_const_nhds.congr (fun x => (h x).symm))

private lemma limit_plug : r.limit.PlugLaw where
  plug_apart h :=
    (r.rep_plug ..).apart (r.rep_plug ..)
      (.of_forall fun x => (r.kit x).plug_apart h)
  plug_apart_extra c p Y k := by
    obtain ⟨y, hy⟩ := UP.RepOb.exists_rep (C := fun _ => W.N) (U := NW.ul) Y
    exact (r.rep_plug c p).apart (hy.tag (r.extra k))
      (.of_forall fun x => (r.kit x).plug_apart_extra c p _ k)
  retag_on c d p :=
    (r.rep_retag ..).on (r.rep_plug ..) (r.rep_plug ..)
      (.of_forall fun x => (r.kit x).retag_on ..)
  retag_self c p :=
    (r.rep_retag ..).eq_of_eq (r.rep_plug ..).id
      (.of_forall fun x => (r.kit x).retag_self ..)
  retag_comp c d e p :=
    ((r.rep_retag ..).comp (r.rep_retag ..)).eq_of_eq (r.rep_retag ..)
      (.of_forall fun x => (r.kit x).retag_comp ..)
  exit_on c p q :=
    (r.rep_exit ..).on (r.rep_plug ..) (r.rep_plug ..)
      (.of_forall fun x => (r.kit x).exit_on ..)
  exit_self c p :=
    (r.rep_exit ..).eq_of_eq (r.rep_plug ..).id
      (.of_forall fun x => (r.kit x).exit_self ..)
  exit_epi c _ _ h :=
    (r.rep_exit ..).epi (.of_forall fun x => (r.kit x).exit_epi _ h)
  exit_comp c _ _ _ h h' :=
    ((r.rep_exit ..).comp (r.rep_exit ..)).eq_of_eq (r.rep_exit ..)
      (.of_forall fun x => (r.kit x).exit_comp c h h')
  retag_exit c d p q :=
    ((r.rep_retag ..).comp (r.rep_exit ..)).eq_of_eq
      ((r.rep_exit ..).comp (r.rep_retag ..))
      (.of_forall fun x => (r.kit x).retag_exit ..)
  rk_plug_anc c := rk_plug r _ _ _ fun x => (r.kit x).rk_plug_anc c
  rk_plug_spr_le c w t :=
    le_of_tendsto (r.rep_plug ..).rk
      (.of_forall fun x => (r.kit x).rk_plug_spr_le ..)
  rk_plug_spr c _ _ hw hp hr :=
    rk_plug r _ _ _ fun x => (r.kit x).rk_plug_spr c hw hp hr
  rk_plug_ind_le c w l t :=
    le_of_tendsto (r.rep_plug ..).rk
      (.of_forall fun x => (r.kit x).rk_plug_ind_le ..)
  rk_plug_ind c _ _ _ hl hw :=
    rk_plug r _ _ _ fun x => (r.kit x).rk_plug_ind c hl hw

/-- Transfer atom law to limit. Passive diagonals (and slots)
are themselves stable on the nose, not just approximable in each
finite system, ensuring uniformity for grid approximation. -/
public theorem limit_atomLaw
    (stable : ∀ x y k b,
      (r.kit x).passiveWindow k b = (r.kit y).passiveWindow k b)
    (diag : ∀ x y k l b b' p,
      (r.kit x).passive k l b b' p = (r.kit y).passive k l b b' p) :
    r.limit.AtomLaw where
  toPlugLaw := limit_plug r
  atom_le t A :=
    (r.rep_atom t A).le (r.rep_board t A).full
      (.of_forall fun x => (r.kit x).atom_le ..)
  atom_free t A hm hi hb :=
    (r.rep_atom t A).eq_of_eq (r.rep_board t A).full
      (.of_forall fun x => (r.kit x).atom_free t A hm hi hb)
  atom_emb t e he :=
    (r.rep_atom ..).le ((r.rep_atom ..).mul (r.rep_boardRest t e).full)
      (.of_forall fun x => (r.kit x).atom_emb t he)
  atom_iso t t' e hf he :=
    (r.rep_atom ..).eq_of_eq ((r.rep_boardMap t t' e).map (r.rep_atom ..))
      (.of_forall fun x => (r.kit x).atom_iso t t' hf he)
  atom_split t _ _ h h₁ h₂ :=
    (r.rep_atom ..).eq_of_eq ((r.rep_atom ..).mul (r.rep_atom ..))
      (.of_forall fun x => (r.kit x).atom_split t h h₁ h₂)
  passive_grille k l b b' p :=
    grille_const
      ((r.rep_passiveWindow k b).congr (.of_forall fun x => stable x 0 k b))
      ((r.rep_passiveWindow l b').congr (.of_forall fun x => stable x 0 l b'))
      ((r.rep_passive k l b b' p).congr (.of_forall fun x => diag x 0 k l b b' p))
      ((r.kit 0).passive_grille ..)
  atom_passive t A i j h hi hj hz p :=
    (r.rep_atom ..).eq_of_eq
      ((r.rep_atom t A).inf ((r.rep_anc t).full.mul (r.rep_passivePanel A i j p)))
      (.of_forall fun x => (r.kit x).atom_passive t A h hi hj hz p)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
