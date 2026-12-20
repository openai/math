module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Press
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.LiftScalars
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Palette
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Linear
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.TowerBasic

/-!
# Obtaining the strict synthetic category
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

section

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {D₀ : ℕ → ℕ} {M : Meter W} {d : State W P E}

def Protects (M : Meter W) (D₀ : ℕ → ℕ) : Prop :=
  ∀ {C R : Sheet} [C.Length] [R.Length] (F : C.Map R) (G : W.N.Map R)
    [F.Total] [G.Total] [F.PP] [G.PP] [F.LengthPreserving] [G.LengthPreserving]
    [C.Linear KB] [R.Linear KB]
    (r : Rep M.S C),
    r.Valid → r.map F = M.coeff.map G → Sep.CatSep D₀ C

theorem meter_choice (b : Blocks) (sep : Sep.CatSep D₀ W.N) :
    ∃ (M : Meter W) (_ : Monoid M.S.Lane) (q : Braid M.S),
      b.pool ⊆ M.g.base ∧ q.Strict M.coeff ∧ IdEdges M.coeff ∧
      UnitScalars KB M.coeff ∧ Protects M D₀ := by
  obtain ⟨g,base⟩ := b.exists_grid
  obtain ⟨_,p,v,palette⟩ := Sep.palette D₀ ⟨W.N.restrictLinear ℚ KB⟩ sep
  obtain ⟨S,m,q,w,i,vw,s,ids,sc,e⟩ := Coefficients.exists_braid KB p v
  refine ⟨⟨g,S,w,vw⟩, m, q, base, s, ids, sc, ?_⟩
  intro C R _ _ F G _ _ _ _ _ _ _ _ r valid eq
  refine palette F G ⟨C.restrictLinear ℚ KB⟩ ⟨R.restrictLinear ℚ KB⟩
    (i.res r) (i.valid_res valid) ?_
  rw [← e]
  exact congrArg i.res eq

local notation "a₀" => W.ract P

theorem sep_play (protect : Protects M D₀) (hd : d.Valid 1)
    {C : Sheet} [C.Length] [C.Linear KB] {F : C.Map (W.R P)}
    [F.Total] [F.PP] [F.LengthPreserving] {r : Rep M.Q C}
    (v : r.Valid) (ev : Realizes F r (d.play M)) :
    Sep.CatSep D₀ C := by
  let i : Inclusion M.S M.Q := {
    lane x := (1, x)
    edge e := (Lane.idEdge 1, e) }
  let G := (a₀).left (d.ob 0)
  have : G.LengthPreserving := .of_rk (fun _ _ =>
    ((a₀).rk_star _ _).trans (by rw [hd.rk_zero,one_mul]))
  apply protect F G _ (i.valid_res v)
  refine (congrArg i.res ev).trans ?_
  apply Rep.ext
  · rfl
  funext x y e
  change d.perm 1 0 ⋆[a₀] M.coeff.arr e = _
  rw [hd.one Width.zero]
  rfl

variable [Monoid M.S.Lane] {q : Braid M.S}

theorem edge_play (str : q.Strict M.coeff) (hd : d.Valid 1)
    (h : UnitScalars KB M.coeff) :
    ScalarEdges KB (M.braid q) (d.play M) := by
  intro k
  obtain ⟨e,he⟩ := h k
  refine ⟨(Lane.idEdge 1,e), ?_, fun l => ?_⟩
  · change d.perm 1 0 ⋆[a₀] M.coeff.arr e = _
    rw [hd.one Width.zero, he, (a₀).id_star_sca]
    rfl
  · change d.perm 1 (Lane.stack (1 : Lane M.g) (Lane.dev l.1)) ⋆[a₀]
      M.coeff.arr (q.right e l.2) = _
    rw [str.right, he, ← Compatible.tensor, str.one, one_mul,
      Lane.stack_one, hd.one (Lane.valid _), (a₀).id_star_sca]
    rfl

end

public theorem supplier [TensorTheory] [Studio] [UsePress] : Supplier where
  supply := by
    intro W _ _ _ _ _ _ P _ E D₀ b good sep
    obtain ⟨M,mon,q,base,str,ids,sc,protect⟩ := meter_choice b sep
    refine ⟨M, fun d hd ext => ?_⟩
    have coh : (M.braid q).Coherent (d.play M) :=
      coherent_both _ hd.dia.on.wallRep M.valid hd.dia.wall_coherent
        (coherent_of_strict M.valid str)
    obtain ⟨C,ab,len,ranked,ten,rec',bi,pl,r,free,strict⟩ :=
      TensorTheory.tensor (M.braid q) (hd.play M) hd.play_zero (hd.play_one str.one) coh
        (fun fr => (Studio.make good hd ext ids fr).grid str)
    obtain ⟨F,t,p,h,ev⟩ := realization free (hd.play M)
    have := F.reflects_of_length
    obtain ⟨l,c,fl⟩ := lift_scalars free strict (edge_play str hd sc) F ev
    have press : Press b d q r F :=
      ⟨base,str,ids,hd,free,strict,Studio.make good hd ext ids free,ev⟩
    obtain ⟨Y,z,s⟩ := UsePress.use press
    exact ⟨C,ab,len,ranked,ten,rec',pl,bi,l,c,Y,F,t,p,h,fl,z,
      sep_play protect hd free.valid ev,s⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
