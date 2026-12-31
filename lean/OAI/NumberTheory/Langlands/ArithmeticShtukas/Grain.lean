module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TwigSeed
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-! Lock the bool diagonal ladder. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Grain
open scoped Ac
open FundamentalCurve Tower WireSys Filter
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable (L : T.Lock) {X Q Y : B.R.N}

private lemma quiet (x : (T.prod Bool).pred X) (hx : (T.const true).mem x) :
    ∃ a, T.axis false a = x := by
  let e : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨z, rfl⟩ := (T.reindex_iff e x).mpr (by
    rintro (_|_) h
    · exact (h ⟨(),rfl⟩).elim
    · exact hx)
  obtain ⟨a, rfl⟩ := T.axis_surjective () z
  exact ⟨a, (T.reindex_axis e () a).symm⟩

private lemma lift (j : Bool) (x : (T.prod Bool).pred X)
    (hx : ∃ a, T.axis j a = x)
    (pass : ∀ h ∈ L.H, T.actAt j (1,h) x = x) :
    ∃ a : L.unary.pred X, T.axis j (L.unarySub.incl a) = x := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨⟨a, L.mem_unarySub.mpr fun h hh => (T.axis j).injective ?_⟩, rfl⟩
  rw [← T.actAt_axis, pass h hh]



omit [T.ProductLaws] in
private lemma frozen (x : (L.prod Bool).pred X) (j : Bool) (h) (hh : h ∈ L.H) :
    T.actAt j (1,h) ((L.prodSub Bool).incl x) = (L.prodSub Bool).incl x := by
  have e : T.here j (1,h) = fun i => (1, if i = j then h else 1) := by
    ext i : 1
    split
    · subst i; exact T.here_self ..
    · exact T.here_ne (by assumption) _
  rw [T.actAt_eq, e]
  exact (L.mem_prodSub.mp x.property) _ (fun _ => by split; exact hh; exact L.H.one_mem)

variable (l : T.Ladder true L.H)

private lemma left (x : (L.prod Bool).pred X) :
    ∃ a : L.unary.pred (X ⊗ₒ l.W),
      T.axis false (L.unarySub.incl a) = l.left ((L.prodSub Bool).incl x) := by
  apply lift _ _ _ (quiet _ (l.left_mem _))
  intro h hh
  rw [T.actAt_eq, l.passive (T.here_ne (by decide) _), ← T.actAt_eq, frozen _ _ _ _ hh]

private lemma right :
    ∃ b : L.unary.pred (X ⊗ₒ l.W),
      T.axis true (L.unarySub.incl b) = (T.prod Bool).ten.lcyl X l.K := by
  obtain ⟨a,ha⟩ := lift L true l.K l.K_mem (fun _ hk => l.invariance hk)
  exact ⟨L.unary.ten.lcyl X a, by rw [Emb.app_lcyl, Emb.app_lcyl, ha]⟩


variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

private lemma read
    (f : Mor (X ⊗ₒ Q) Y) (a b : L.unary.pred Y)
    (joint : ∀ d, T.residue true false d
        (T.axis false (L.unarySub.incl a) ⊔ T.axis true (L.unarySub.incl b)) =
      T.residue true false d (T.axis false (L.unarySub.incl a)) ⊔
        T.residue true false d (T.axis true (L.unarySub.incl b)))
    (pull : ∀ d, T.residue true false d
        ((T.prod Bool).pre f (T.axis false (L.unarySub.incl a) ⊔ T.axis true (L.unarySub.incl b))) =
      (T.prod Bool).pre f (T.residue true false d (T.axis false (L.unarySub.incl a)) ⊔
        T.residue true false d (T.axis true (L.unarySub.incl b)))) :
    Grain L f a b := by
  have dl := T.diagLaws (by decide : false ≠ true)
  have rhs (d) :
      (L.prodSub Bool).incl (L.axis false (a ⊔ L.shift d b)) =
        T.residue true false d (T.axis false (L.unarySub.incl a)) ⊔
          T.residue true false d (T.axis true (L.unarySub.incl b)) := by
    rw [L.incl_axis, RawPP.Hom.app_sup, RawPP.Hom.app_sup, L.incl_shift, dl.residue_axis,
      (dl.tangent d).fixed (T.axis_const (by decide : true ≠ false) _)]
  have je :
      (L.prodSub Bool).incl (braidJoin L a b) =
        T.axis false (L.unarySub.incl a) ⊔ T.axis true (L.unarySub.incl b) := by
    rw [braidJoin, RawPP.Hom.app_sup, L.incl_axis, L.incl_axis]
  constructor
  · intro d
    rw [← (L.axis false).rk_app, ← (L.prodSub Bool).incl.rk_app, rhs, ← joint,
      (dl.tangent d).rank, ← je, Emb.rk_app]
  · intro d
    rw [← (L.axis false).rk_app, ← (L.prodSub Bool).incl.rk_app, RawPP.Hom.app_pre, RawPP.Hom.app_pre,
      rhs, ← pull, (dl.tangent d).rank, ← je, ← RawPP.Hom.app_pre, Emb.rk_app]


omit [T.ProductLaws] [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private lemma positive : 0 < (T.prod Bool).mass l.W := by
  let S := T.prod Bool
  obtain ⟨g,h⟩ := l.split
  by_contra! he
  have e : S.map l.rad ⊤ = ⊥ := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [S.rk_bot]
    exact le_trans (rk_mono le_top) he
  have q : (⊤ : S.pred l.Q) = ⊥ := by
    rw [← S.map_aid ⊤, ← h, S.map_seq, e, S.map_bot]
  exact l.pos.ne (by rw [← S.rk_top, q, S.rk_bot])

lemma has : HasGrain L := by
  intro X hx s hs δ hd
  let i := (L.prodSub Bool).incl
  obtain ⟨ls,hl⟩ := T.diagLadders true L.H
  have ev (x : (L.prod Bool).pred X) := hl (i x) (frozen L x true) δ hd
  obtain ⟨n, hn⟩ := (eventually_all_finite hs |>.mpr (fun x _ => ev x)).exists
  let l := ls n
  choose a ha using (left L l (X := X))
  obtain ⟨b,hb⟩ := right L l (X := X)
  refine ⟨l.Q, X ⊗ₒ l.W, ?_, ?_, X ◁ₐ l.rad, a, b, ?_, ?_, ?_⟩
  · rw [i.mass_eq]; exact l.pos
  · rw [WireSys.mass_tensor, i.mass_eq l.W]
    exact mul_pos hx (positive L l)

  · intro x y h
    rw [← L.unarySub.incl.app_le_app, ← (T.axis false).app_le_app, ha, ha]
    exact l.mono X (i.app_le_app.mpr h)
  · intro x
    have flat := (l.diagFlat (i x)).2 false (by decide)
    apply read
    · intro d; rw [ha, hb]; exact (flat d).joint
    · intro d; rw [ha, hb]; exact (flat d).final
  · intro x hx
    rw [← dist_eq_rdist, ← i.dist_app, i.mass_eq, i.app_pre, i.app_cyl, braidJoin, i.app_sup,
      L.incl_axis, L.incl_axis, ha, hb]
    exact hn x hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Grain
