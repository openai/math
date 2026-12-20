module

public import OAI.NumberTheory.BSD.Central.Deck.Sum
import OAI.NumberTheory.BSD.Cat.Neutral.Coherence
import OAI.NumberTheory.BSD.Cat.Ultra.Mk
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Vert
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Desc
import OAI.NumberTheory.BSD.Cat.Ultra.LinearCompose
import OAI.NumberTheory.BSD.Cat.Ultra.FlattenSquare
import OAI.NumberTheory.BSD.C03.Transport.Link

/-!
We build shops using rank ultraproducts and their universal property.
Specifically, this works for the inner environments, or directly for
the outer environments. For the latter we also need the flattened
version, with the **same** lift and arrow from the old category; for
this we flatten monoidal squares. This works on the entire rank
category despite the lift not being assumed full.

Check the bundle-link condition on such flattened data by first
testing on globally bounded inputs of the neutral stage, using patched
links for the rest.
-/

namespace OAI.NumberTheory.BSD.Deck

open ShaFiniteness Stage

/-! A compatibility test for the rank → generic square:
do generic links lift to bundle links? It suffices to check one top link on
each family bounded *everywhere*, by patching. -/
section Patch

open ShaFiniteness Stage Obj Filter Function

variable {A B : AC} [A.Tensor] [B.Tensor]
variable {I : Type} {u : Ultrafilter I}
variable {P : AC.Transport u (fun _ => A) B}
variable {N : Stage} {Q : Transport (fun _ : I => A.N) N} [Q.Exact]
variable {F : AddFun N B.N}

private theorem clear_of_bounded (hq : Q.Ultra u)
    (σ : Transport.Square (fun i => i) (fun _ => A.nG) (B.nG.comp F) Q P.G)
    (h : ∀ (r : ℝ) (X : I → A.N.Obj), (∀ i, (X i).vol ≤ r) →
      ∃ x, ∃ m : Q.Link X x,
      ∃ b : P.Link (fun i => A.nb (X i)) (B.nb (F.obj x)),
        σ.Compat (fun i => A.nG.root (X i)) ((B.nG.comp F).root x) m b.fiber)
    {X : I → A.N.Obj} {x} (m : Q.Link X x) :
    ∃ b : P.Link (fun i => A.nb (X i)) (B.nb (F.obj x)),
      σ.Compat (fun i => A.nG.root (X i)) ((B.nG.comp F).root x) m b.fiber := by
  obtain ⟨r, hr⟩ := hq.bounded m.adm
  simp only [Pi.one_apply, one_mul] at hr
  obtain ⟨i₀, h₀⟩ := hr.exists
  have (i : I) : ∃ Y : A.N.Obj, ∃ f : Y ⟶ₒ X i, Y.vol ≤ r ∧ ((X i).vol ≤ r → Bijective f) := by
    by_cases h : (X i).vol ≤ r
    · exact ⟨_, (X i).id, h, fun _ => bijective_id⟩
    · exact ⟨X i₀, 0, h₀, fun he => (h he).elim⟩
  choose Y f hy hf using this
  obtain ⟨y, n, b, hb⟩ := h r Y hy
  have hnm := n.rel_map m f
  let := hq.strict
  have hn := hr.mono hf
  let e : y ≅ₒ x := ⟨_, hq.bijective hnm hn⟩
  let p := B.nbIso (F.mapIso e)
  obtain ⟨b', hbb'⟩ := b.exists_patch (fun i => A.nbMap (f i))
    (hn.mono fun i hi => (A.nC.mapIso ⟨f i, hi⟩).bijective) p
  exact ⟨b', hb.of_surjective hnm hbb'.fiber
    (fun i => A.nG.root_rel_map (f i)) ((B.nG.comp F).root_rel_map e.hom)
    p.fiber.surjective⟩

end Patch

variable {I : Type} {u : Ultrafilter I}

/-- Outer rank stage over a family of ACs. -/
private theorem lift_exists
    {A : I → AC} {B : AC}
    [∀ i, (A i).Tensor] [B.Tensor] [∀ i, (A i).Ntensor] [B.Ntensor]
    {kA : ∀ i, (A i).KLin Kalg} {kB : B.KLin Kalg}
    {P : AC.Transport u A B} (hl : P.Linear kA kB)
    {C : I → Stage} [∀ i, (C i).Bounded] [∀ i, (C i).Tensor]
    [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol]
    [UFree u]
    (kC : ∀ i, (C i).KLin Kalg)
    (L : ∀ i, AddFun (C i) (A i).N)
    [∀ i, (L i).Exact] [∀ i, (L i).Monoidal] [∀ i, (L i).Vol]
    (hL : ∀ i, (L i).Linear (kC i).toScalars (kA i).N.toScalars) :
    ∃ (N : Stage) (_ : N.Full) (_ : N.Bounded)
        (_ : N.Tensor) (_ : N.TensorFlat) (_ : N.TensorVol)
        (kN : N.KLin Kalg)
        (F : AddFun N B.N) (_ : F.Exact) (_ : F.Monoidal) (_ : F.Vol)
        (T : Transport C N) (_ : T.Exact) (_ : T.Monoidal)
        (σ : Transport.Square (fun i => i) (fun i => (A i).nG.comp (L i))
          (B.nG.comp F) T P.G),
      F.Linear kN.toScalars kB.N.toScalars ∧
      T.Ultra u ∧ T.Linear (fun i => (kC i).toScalars) kN.toScalars ∧
      σ.IsMonoidal ∧
      ∀ {X x} (m : T.Link X x),
        ∃ b : P.Link (fun i => (A i).nb ((L i).obj (X i))) (B.nb (F.obj x)),
          σ.Compat (fun i => ((A i).nG.comp (L i)).root (X i))
            ((B.nG.comp F).root x) m b.fiber := by
  obtain ⟨N, _, _, _, _, _, kN, T, _, _, hu, ht⟩ := Transport.exists_ultra_linear C u kC
  obtain ⟨F, _, _, _, τ, hτ⟩ :=
    Transport.Square.exists_monoidal_limit (fun i => i) L hu P.limitN
      (Ultrafilter.map_id' _) P.admN
  refine ⟨N, inferInstance, inferInstance, _, inferInstance, inferInstance, kN,
    F, inferInstance, _, inferInstance, T, _, _, τ.vert P.nSqG,
    τ.linear_right ht hl.N hL, hu, ht, hτ.vert P.monoidal_nSqG, ?_⟩
  intro X x m
  have hw := τ.compat_bottom (fun i => (L i).root (X i)) (F.root x) m
  exact ⟨_, hw.vert (P.compat_nbLink_fiber _)⟩

public theorem shopBuild : ShopBuild where
  env {G D I} s := by
    obtain ⟨N, _, _, _, _, _, kN, lift, _, _, _, PN, _, _, sqn, linear_lift,
      ultra_PN, linear_PN, monoidal_sqn, clear⟩ :=
        lift_exists s.linear (fun _ => D.k.N) (fun _ => .id D.A.N) (fun _ _ _ => rfl)
    exact ⟨{ N, kN, lift, PN, linear_lift, ultra_PN, linear_PN, sqn, monoidal_sqn, clear }⟩
  opens s b := fun _ _ => fun hu hl => by
    obtain ⟨old, _, _, _, sqm, monoidal_sqm⟩ :=
      Transport.Square.exists_monoidal_ultra (fun i => i) (fun _ => b.old) hu
        s.ultra_PN (Ultrafilter.map_id' _)
    exact ⟨{ old, sqm, monoidal_sqm
             linear_old := sqm.linear_right hl s.linear_PN (fun _ => b.linear_old) }⟩

variable {G : PhaseGroup} {D : Deck G} {J : I → Type}

private theorem envSum [UFree u] (s : ∀ i, D.Env (J i))
    (S : Screen.Sum u (fun i => (s i).toScreen)) :
    Nonempty (Env.Sum u s) := by
  obtain ⟨N, _, _, _, _, _, kN, lift, _, _, _, PN, _, _, sqn, linear_lift,
    ultra_PN, linear_PN, monoidal_sqn, clear⟩ :=
      lift_exists S.outer_linear (fun i => (s i).kN)
        (fun i => (s i).lift) (fun i => (s i).linear_lift)
  obtain ⟨Q, _, _, flattenN, hu, monoidal_flattenN⟩ :=
    ultra_PN.exists_flatten_monoidal (C := fun _ => D.A.N) (fun i => (s i).ultra_PN)
  obtain ⟨σ, hm, hσ⟩ :=
    Transport.Square.exists_flatten (L := fun _ => D.A.nG)
      ultra_PN (fun i => (s i).ultra_PN) hu
      S.outer.ultra (fun i => (s i).tr.ultra) S.tr.ultra
      monoidal_flattenN S.flatten.monoidal
      (fun i => (s i).monoidal_sqn) monoidal_sqn
  refine ⟨{
    toScreenSum := S
    over := {
      N, kN, lift, linear_lift
      PN := Q
      ultra_PN := hu
      linear_PN := flattenN.linear (S := fun _ => D.k.N) linear_PN
        (fun i => (s i).linear_PN)
      sqn := σ
      monoidal_sqn := hσ
      clear := clear_of_bounded hu σ ?_
    }
    PN, ultra_PN, linear_PN, sqn, monoidal_sqn, clear
    flattenN, monoidal_flattenN
    flat_sqn a b c l m :=
      (hm (l := a) (fun i => (s i).sqn.compat_bottom (fun j => a ⟨i, j⟩) (b i) (l i))
        (sqn.compat_bottom b c m)).eq_bottom.symm
  }⟩
  -- Remaining: clarity in the flattened square for globally bounded families.
  -- For these, we can work exclusively with links on **every** row.
  intro r X hr
  have ha i : (s i).PN.adm (fun j => X ⟨i, j⟩) :=
    (s i).ultra_PN.adm ⟨r, .of_forall (fun j => by simpa using hr ⟨i, j⟩)⟩
  let Y i := (s i).PN.obj (ha i)
  have hb : PN.adm Y := by
    apply ultra_PN.adm
    refine ⟨r, .of_forall (fun i => ?_)⟩
    rw [Pi.one_apply, one_mul]
    exact le_of_tendsto ((s i).ultra_PN.tendsto_obj (ha i))
      (.of_forall (fun j => by simpa using hr ⟨i, j⟩))
  choose b h using fun i => (s i).clear ((s i).PN.root (ha i))
  obtain ⟨d, hd⟩ := clear (PN.root hb)
  refine ⟨_, flattenN.link (fun i => (s i).PN.root (ha i)) (PN.root hb),
    S.flatten.link b d, ?_⟩
  exact hm h hd

public theorem shopSumBuild [ScreenAPI] : ShopSumBuild where
  build {G D I J} u _ s b f := by
    obtain ⟨S⟩ := ScreenAPI.sum u (fun i => (s i).toScreen)
    obtain ⟨E⟩ := envSum (fun i => (s i).toEnv) S
    obtain ⟨M, _, _, _, _, _, kM, PM, _, _, ultra_PM, linear_PM⟩ :=
      Transport.exists_ultra_linear (fun i => (s i).M) u (fun i => (s i).kM)
    obtain ⟨old, _, _, _, sqm, monoidal_sqm⟩ :=
      Transport.Square.exists_monoidal_ultra (fun i => i) (fun i => (s i).old)
        ultra_PM E.ultra_PN (Ultrafilter.map_id' _)
    obtain ⟨R, _, _, A, hu, hA⟩ :=
      ultra_PM.exists_flatten_monoidal (C := fun _ => b.M) (fun i => (f i).ultra_PM)
    obtain ⟨σ, _, hσ⟩ :=
      Transport.Square.exists_flatten (L := fun _ => b.old)
        ultra_PM (fun i => (f i).ultra_PM) hu
        E.ultra_PN (fun i => (s i).ultra_PN) E.over.ultra_PN
        hA E.monoidal_flattenN
        (fun i => (f i).monoidal_sqm) monoidal_sqm
    exact ⟨{
      toEnvSum := E
      overM := {
        M, kM, old
        linear_old := sqm.linear_right linear_PM E.linear_PN (fun i => (s i).linear_old)
      }
      PM, ultra_PM, linear_PM, sqm, monoidal_sqm
    }, ⟨{
      PM := R
      ultra_PM := hu
      linear_PM := A.linear (S := fun _ => b.kM) linear_PM (fun i => (f i).linear_PM)
      sqm := σ
      monoidal_sqm := hσ
    }⟩⟩

end OAI.NumberTheory.BSD.Deck
