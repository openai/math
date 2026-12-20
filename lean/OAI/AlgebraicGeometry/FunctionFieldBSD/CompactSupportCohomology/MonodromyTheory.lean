module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Monodromy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Obs
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Devissage
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ProbeSES
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Detect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ProbeDual

/-!
# Dévissage, duality and trace criteria for lisse sheaves
-/

open Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open FRep

variable {S : Site} {G : Type} [Group G]
  {ℓ : ℕ} [Fact ℓ.Prime]

public theorem Monodromy.lisseMod (m : Monodromy S G)
    {M : FRep G} {n : ℕ} (h : Kill n M) : LisseMod n (m.obj M) :=
  ⟨m.lisse _, fun _ => h⟩

public theorem Monodromy.localFree (m : Monodromy S G)
    {M : FRep G} {n : ℕ} (h : ZFree n M) : LocalFree n (m.obj M) :=
  ⟨m.lisse _, fun _ => h⟩

public theorem devissage (conn : S.Preconnected) (b : S.pt)
    (P : AbSh.{_,0} S → Prop)
    (permute : ∀ (G : Type) [Group G] [Finite G] (m : Monodromy S G)
      (X : Type) [MulAction G X] [Finite X] [Nonempty X] [MulAction.IsPretransitive G X],
      P (m.obj (perm G X ℓ)))
    (extension : ∀ {A B C : AbSh S} {f : A.Hom B} {g : B.Hom C},
      AbSh.ShortExact f g → P A → P C → P B)
    (split : ∀ {A B : AbSh S} (i : A.Hom B) (p : B.Hom A),
      p.comp i = .id A → P B → P A)

    {k : ℕ} {A : AbSh S} (ha : LisseMod (ℓ^k) A) : P A := by
  obtain ⟨G,_,_,m,M,i,hi⟩ := Monodromy.present conn b A ha.lisse
  have kill : Kill (ℓ^k) M := (ha.kill b).of_injective (hi b).1
  refine split (i.binv hi) i (i.comp_binv hi) ?_
  refine FRep.devissage (fun B => P (m.obj B)) (permute G m)
    (fun s => extension (m.shortExact s)) ?_ M kill
  intro B C i p h
  exact split (m.map i) (m.map p) (by rw [← m.map_comp,h,m.map_id])

namespace Obs

variable (D : Obs S) (m : Monodromy S G)

private noncomputable abbrev probe : Probe G where
  obj A := D.obj (m.obj A)
  map := D.map.comp m.map
  id := D.id
  comp f g := D.comp (m.map f) (m.map g)
  phi A := D.phi (m.obj A)
  comm f := D.comm (m.map f)

private lemma probe_good {n : ℕ} (h : D.Good n) : (D.probe m).Good n :=
  Probe.good_of_ses _ _
    (fun ha => h.finite (m.lisseMod ha))
    (fun ha hb hc s =>
      h.ses (m.lisseMod ha) (m.lisseMod hb) (m.lisseMod hc) (m.shortExact s))

private lemma probe_right {n : ℕ} (h : D.Right n) : (D.probe m).Right n := by
  intro A B ha hb f surj
  obtain ⟨C,g,s⟩ := f.exists_ses_left surj
  exact h (m.lisseMod (ha.of_injective s.inj))
    (m.lisseMod ha) (m.lisseMod hb) (m.shortExact s)


public lemma free (conn : S.Preconnected) (b : S.pt)
    {k : ℕ} (hk : 0 < k) (good : D.Good (ℓ^k))
    {A} (ha : LocalFree (ℓ^k) A) :
    ZFree (ℓ^k) (D.obj A) := by
  obtain ⟨G,_,_,m,M,i,hi⟩ := Monodromy.present conn b A ha.lisse
  have hm : ZFree (ℓ^k) M :=
    (ha.free b).of_equiv (AddEquiv.ofBijective _ (hi b)).symm
  let := Fintype.ofFinite G
  exact ((D.probe m).free_of_good (D.probe_good m good) hk dvd_rfl hm).of_bijective (D.map_iso i hi)

public theorem duality (conn : S.Preconnected) (b : S.pt) (right : D.Right ℓ)
    (const : Nat.card (D.obj (AbSh.const S (ZMod ℓ))) = ℓ)
    (regular : ∀ (G : Type) [Group G] [Fintype G] (m : Monodromy S G),
      Nat.card (D.obj (m.obj (reg G ℓ))) = ℓ)
    {A} (ha : LisseMod ℓ A) :
    Bijective (D.map (A := A) (B := AbSh.const S (ZMod ℓ))) := by
  obtain ⟨G,_,_,m,M,i,hi⟩ := Monodromy.present conn b A ha.lisse
  have hm : Kill ℓ M := (ha.kill b).of_injective (hi b).1
  let := Fintype.ofFinite G
  have iso x : Bijective ((m.ofTriv ℓ).app x) := bijective_id
  apply D.full_iso i hi (m.ofTriv ℓ) iso

  exact (Function.Bijective.of_comp_iff _ m.map_bijective).mp <|
    (D.probe m).duality (D.probe_right m right)
      ((Nat.card_congr (.ofBijective _ (D.map_iso _ iso))).trans const) (regular G m) hm

private lemma to_probe (conn : S.Preconnected) (b : S.pt)
    (good : ∀ k : ℕ, 0 < k → D.Good (ℓ^k))
    {A : AbSh S} {M : FRep G} {k : ℕ} (hk : 0 < k) (hm : ZFree (ℓ^k) M.V)
    (e : (m.obj M).Hom A) (he : ∀ x, Bijective (e.app x)) :
    D.trace (ℓ^k) (.id A) = (D.probe m).tests ℓ k M (.id M) :=
  (D.trace_iso (D.free conn b hk (good k hk) (m.localFree hm))
    e he (f := .id _) (g := .id _) rfl).symm

private lemma expandable [Fintype G] (good : ∀ k : ℕ, 0 < k → D.Good (ℓ^k)) :
    Expandable ((D.probe m).tests ℓ) :=
  Probe.expandable _ fun k hk => D.probe_good m (good k hk)

public theorem trace_detect
    (conn : S.Preconnected) (b : S.pt)
    {D₁ D₂ : Obs S} {I : Type*} [Fintype I] {E : I → Obs S}
    (h₁ : ∀ k : ℕ, 0 < k → D₁.Good (ℓ^k))
    (h₂ : ∀ k : ℕ, 0 < k → D₂.Good (ℓ^k))
    (hE : ∀ i (k : ℕ), 0 < k → (E i).Good (ℓ^k))
    (test : ∀ (G : Type) [Group G] [Fintype G] (m : Monodromy S G) (g : G)
        (k : ℕ), 0 < k →
      let f := m.map (right (n := ℓ^k) g)
      ∑ i, (E i).trace (ℓ^k) f = -D₁.trace (ℓ^k) f + D₂.trace (ℓ^k) f)
    {k : ℕ} (hk : 0 < k)
    {A} (ha : LocalFree (ℓ^k) A) :
    ∑ i, (E i).trace (ℓ^k) (.id A) =
      -D₁.trace (ℓ^k) (.id A) + D₂.trace (ℓ^k) (.id A) := by
  obtain ⟨G,_,_,m,M,e,he⟩ := Monodromy.present conn b A ha.lisse
  have hm : ZFree (ℓ^k) M := (ha.free b).of_equiv (AddEquiv.ofBijective _ (he b)).symm
  let := Fintype.ofFinite G

  rw [D₁.to_probe m conn b h₁ hk hm e he, D₂.to_probe m conn b h₂ hk hm e he]
  refine Eq.trans (Finset.sum_congr rfl fun i _ =>
    (E i).to_probe m conn b (hE i) hk hm e he) ?_
  have L := Expandable.sum Finset.univ fun i => (E i).expandable m (hE i)
  have R := (D₁.expandable m h₁).neg.add (D₂.expandable m h₂)
  have ag := L.agree R
  simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply] at ag
  exact ag (fun j hj h => test G m h j hj) hk hm _

end Obs
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
