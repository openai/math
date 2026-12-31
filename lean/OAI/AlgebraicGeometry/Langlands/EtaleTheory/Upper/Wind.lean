module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicTensor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-! Wind: the negative Tate turn. Its use with a point cycle. -/

set_option autoImplicit false

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory Site Function

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc}

namespace Wind

private lemma stepDvd (ℓ n : ℕ) : ℓ^(n+1) ∣ ℓ^(n+1+1) :=
  pow_dvd_pow _ (Nat.le_succ _)

private abbrev U (ℓ : ℕ) (X : Spc) := Adic.unit ℓ etale X

private lemma preb (h : InvertibleOn X ℓ) (n) :
    (NegTwist.pre (h.pow _) (h.pow _) ((U ℓ X).obj n) (stepDvd ℓ n)).Bijective :=
  NegTwist.pre_bijective _ _ _ _ ((U ℓ X).killed n)

end Wind

open Wind

public def Wind (h : InvertibleOn X ℓ) : Adic ℓ etale X where
  obj n := NegTwist (h.pow (n+1)) ((U ℓ X).obj n)
  step n := ((preb h n).symm).comp (NegTwist.map _ ((U ℓ X).step n))
  killed n p f := by
    apply AddMonoidHom.ext
    intro x
    change _ →+ _ at f
    change (ℓ ^ (n+1) • f) x = 0
    simpa using ((U ℓ X).killed n p (f x))

namespace Wind

open NumberTheory.Langlands

variable (h : InvertibleOn X ℓ)

public lemma lisse (n) : ((Wind h).obj n).FinLisse := by
  refine Sh.FinLisse.local_chart fun p => (Mu.near_basis p ((h.pow (n+1)) p)).mono ?_
  rintro Z u ⟨b⟩
  apply (Sh.finLisse_bijective _ (NegTwist.eval_bijective ((h.pull u).pow _)
    ((U ℓ Z).obj n) b ((U ℓ Z).killed n))).mpr
  have : ((U ℓ Z).obj n).Framed (𝟙 Z) := by
    refine ⟨(Tower.scalar ℓ).obj n, Tower.finiteLevels_scalar _ _, fun i _ => i,
      fun i => ?_, fun _ => bijective_id⟩
    exact Sh.const_mem _ _ _
  exact this.lisse

private abbrev ev (p : etale.Pt X) (n) :=
  (NegTwist.pair (h.pow (n+1)) ((U ℓ X).obj n)).pt p

private lemma step (p : etale.Pt X) (n) (f : ((Wind h).pt p).obj (n+1)) (x) :
    ev h p n (((Wind h).pt p).step n f) ((Mu.down X (stepDvd ℓ n)).pt p x) =
      (Tower.scalar ℓ).step n (ev h p (n+1) f x) := by
  exact congrArg (fun g => (NegTwist.pair (h.pow _) ((U ℓ X).obj n)).pt p g x)
    ((preb h n).apply_symm_apply p ((NegTwist.map _ ((U ℓ X).step n)).pt p f))

private def reeds (ℓ : ℕ) [Fact ℓ.Prime] (p : etale.Pt X) : Tower ℓ where
  obj n := (Mu X (ℓ^(n+1))).pt p
  step n := (Mu.down X (stepDvd ℓ n)).pt p
  killed _ := Mu.killed _

include h in
private lemma basis (p : etale.Pt X) (n : ℕ) :
    Nonempty (Mu.Basis (spec p.F) (ℓ^(n+1))) := by
  obtain ⟨ζ,hζ⟩ := Mu.primitive_exists _ (h.pow (n+1) p)
  exact ⟨.ofRoot ζ hζ⟩

set_option backward.isDefEq.respectTransparency.types false in
public lemma rank (p : etale.Pt X) :
    ∃ f : ((Wind h).pt p).Hom (Tower.scalar ℓ), f.Bijective := by
  let q := Pt.origin (S := etale) p.probe
  let B (n) := Mu.Basis (spec p.F) (ℓ^(n+1))
  have shift {n m} (e : n ≤ m) (c : B m) :
      ∃ b : B n, (reeds ℓ p).drop e (c.pt q) = b.pt q := by
    induction e with
    | refl => exact ⟨c,by simp [Tower.drop_self]⟩
    | @step m e ih =>
      rw [Tower.drop_succ _ e]
      exact ih (c.down (stepDvd ℓ m))
  let b n := (basis h p n).some
  have fin : (reeds ℓ p).FiniteLevels := fun _ => Mu.finite p
  obtain ⟨y,hy⟩ := fin.cluster fun n => (b n).pt q
  refine ⟨⟨fun n => (ev h p n).flip (y.val n), fun n => ?_⟩, fun n => ?_⟩
  · rw [← y.compat n]
    exact fun x => (step h p n x _).symm
  · obtain ⟨m,e,hm⟩ := hy n
    obtain ⟨c,hc⟩ := shift e (b m)
    change Bijective ((ev h p n).flip (y.val n))
    rw [← hm,hc]
    exact NegTwist.eval_bijective ((h.pull p.x).pow _) _ c ((U ℓ _).killed n) q

public lemma inherit_sound {T V : Tower ℓ} {f : T.Hom V} (b : f.Bijective) (s : V.Sound) :
    T.Sound := by
  let e := (LinearEquiv.ofBijective _ b.lim).symm
  have := s.finite
  have := s.free
  have val (n) (x) : f.app n ((e x).val n) = x.val n :=
    congrArg (fun z => Tower.lim.val z n) (e.symm_apply_apply x)
  apply (Tower.sound_of e.toLinearMap.toAddMonoidHom ?_ ?_).1
  · intro n y
    obtain ⟨x,hx⟩ := s.surj n (f.app n y)
    exact ⟨x,(b n).1 ((val _ x).trans hx)⟩
  · intro n x hx
    exact s.ker n x ((val n x).symm.trans ((congrArg (f.app n) hx).trans (map_zero _)))

public lemma sound (p : etale.Pt X) : ((Wind h).pt p).Sound := by
  obtain ⟨_,b⟩ := rank h p
  exact inherit_sound b (Tower.scalar_sound ℓ)

-- Frobenius scalar
section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {n : ℕ}
    {x : spec Ω ⟶ X}

private lemma root_step (hx : GFFixed p n x) {m : ℕ} [NeZero m]
    (ζ : Ω) (hz : IsPrimitiveRoot ζ m) :
    let b := (Mu.Basis.ofRoot ζ hz).pt (geoPt (𝟙 _))
    (p^n : ℕ) • ((Mu X m).step hx.step b) = b := by
  let b := (Mu.Basis.ofRoot ζ hz).pt
  let i := geoPt (𝟙 (spec Ω))
  let r := geoPt (spGF Ω p n)
  have aux (y : spec Ω ⟶ X) (e : spGF Ω p n ≫ x = y) :
      (Mu X m).step (p := geoPt x) (q := geoPt y) ⟨_,e⟩ (b i) = b r := by
    subst y
    exact (Mu X m).step_into (p := geoPt x) r ⟨b,(Mu.Basis.ofRoot ζ hz).mem⟩
  change _ • (Mu X m).step _ _ = _
  rw [show (Mu X m).step hx.step (b i) = b r from aux _ hx]
  have read (f : spec Ω ⟶ spec Ω) :
      ((Mu.read m i (b (geoPt f))).toMul.val : Ω) = ringOfSpec f ζ :=
    Mu.Basis.read_ofRoot _ _ (geoPt f)
  apply Mu.read_injective m i
  rw [map_nsmul]
  apply Additive.toMul.injective
  apply Units.ext
  change (Mu.read m i (b (geoPt (spGF _ _ _)))).toMul.val ^ _ =
    (Mu.read m i (b (geoPt (𝟙 _)))).toMul.val
  rw [read, read, ringOfSpec_id, spGF, ringOfSpec_sp]
  exact gFrob_apply_pow ..

private lemma scalar_gf (hx : GFFixed p n x) (k : ℕ) (w) :
    ((Wind h).gf hx).app k w = (p^n : ℕ) • w := by
  obtain ⟨ζ,hζ⟩ := Mu.primitive_exists _ ((h.pow (k+1)).atField x)
  let b := Mu.Basis.ofRoot ζ hζ
  let i := geoPt (𝟙 (spec Ω))
  have inj := NegTwist.eval_injective ((h.pull x).pow _) ((U ℓ _).obj k) b i
  have c (a) : ((U ℓ X).obj k).step hx.step a = a :=
    Sh.step_global _ _ (Sh.const_mem _ _ a)
  have key := (NegTwist.pair (h.pow _) ((U ℓ X).obj k)).step hx.step w (b.pt i)
  rw [c] at key
  apply inj
  erw [map_nsmul]
  change ev h (geoPt x) k (((Wind h).gf hx).app k w) (b.pt i) = (p^n : ℕ) • ev h (geoPt x) k w (b.pt i)
  conv_lhs => rw [← show _ = b.pt i from root_step hx ζ hζ, map_nsmul]
  exact congrArg ((p^n : ℕ) • ·) key.symm

public lemma gf (hx : GFFixed p n x) (w) :
    ((Wind h).gf hx).Q w = (p^n : ℕ) • w := by
  induction w using Tower.Q_induction with
  | of w =>
    rw [Tower.Hom.Q_of, ← map_nsmul]
    congr 1
    apply Tower.lim.ext'
    intro k
    rw [Tower.Hom.lim_val, Tower.lim.nsmul_val, scalar_gf]
  | add => simp [*, smul_add]
  | smul a w hw => rw [map_smul, hw, smul_comm]

end

variable (A : Adic ℓ etale X)

/-- Wind × A → NegTwist(A) at each level. -/
private def wrap (n) :
    ((Wind h).obj n).Pair (A.obj n) (NegTwist (h.pow (n+1)) (A.obj n)) where
  pt p := AddMonoidHom.mk'
    (fun w => AddMonoidHom.mk'
      (fun a => ((A.action.app n).pt p).flip a |>.comp (ev h p n w))
      (by intro a b; apply AddMonoidHom.ext; intro x; exact map_add ((A.action.app n).pt p (ev h p n w x)) a b))
    (by
      intro w v
      apply AddMonoidHom.ext; intro a
      apply AddMonoidHom.ext; intro x
      change ((A.action.app n).pt p).flip a (ev h p n (w+v) x) = _
      erw [map_add, AddMonoidHom.add_apply]; rfl)
  mem hw ha _ u _ ht := (A.action.app n).mem (hw u _ ht) ((A.obj n).mem_pull ha u)

private lemma wrap_step (n p w a) :
    (NegTwist.map (h.pow (n+2)) (A.step n)).pt p (((wrap h A (n+1)).pt p) w a) =
      (NegTwist.pre (h.pow _) (h.pow _) _ (stepDvd ℓ n)).pt p
        (((wrap h A n).pt p) (((Wind h).step n).pt p w) ((A.step n).pt p a)) := by
  apply AddMonoidHom.ext; intro x
  change (A.step n).pt p ((A.action.app (n+1)).pt p (ev h p (n+1) w x) a) =
    (A.action.app n).pt p (ev h p n ((((Wind h).pt p).step n) w)
      ((Mu.down _ (stepDvd ℓ n)).pt p x)) ((A.step n).pt p a)
  rw [step]; exact A.action.comm n p _ _

private lemma wrap_map {B} (f : A.Hom B) (n p w a) :
    (NegTwist.map (h.pow (n+1)) (f.app n)).pt p (((wrap h A n).pt p) w a) =
      ((wrap h B n).pt p) w ((f.app n).pt p a) := by
  apply AddMonoidHom.ext; intro x
  exact f.comm_action n p (ev h p n w x) a

private lemma wrap_onto (n) (p : etale.Pt X)
    (f : (NegTwist (h.pow (n+1)) (A.obj n)).pt p) :
    ∃ w a, (wrap h A n).pt p w a = f := by
  let q := Pt.origin (S := etale) p.probe
  obtain ⟨b⟩ := basis h p n
  have g := NegTwist.eval_bijective ((h.pull p.x).pow _) _ b ((U ℓ _).killed n) q
  obtain ⟨w,hw⟩ := g.2 (1 : Ab.residue (ℓ^(n+1)))
  change ev h p n w (b.pt q) = _ at hw
  have i := NegTwist.eval_injective ((h.pull p.x).pow _) ((A.pull p.x).obj n) b q
  let a := (NegTwist.pair (h.pow _) _).pt p f (b.pt q)
  refine ⟨w,a,i ?_⟩
  change (A.action.app n).pt p (ev h p n w (b.pt q)) a = a
  rw [hw]; exact (A.killed n).action_one p a

private def post {A B F G : Sh etale X} (m : A.Pair B F) (g : F.Hom G) : A.Pair B G where
  pt p := AddMonoidHom.mk' (fun x => (g.pt p).comp (m.pt p x)) (by
    intro x y
    ext
    simp)
  mem s t := g.mem (m.mem s t)

private lemma comp_val {A B C : Sh etale X} (f : A.Hom B) (g : B.Hom C) (p x) :
    (g.comp f).pt p x = g.pt p (f.pt p x) := rfl

variable {π : X ⟶ Y} {h}

/-- Point cycle map pairing. -/
public def gust (c : PointCycle π h) : (Wind h).Pair A ((A.image π 2).pull π) where
  app n := post (wrap h A n) (c.act n (A.killed n))
  comm n := by
    intro p w a
    have hn := (A.killed n).dvd (stepDvd ℓ n)
    have e := congrArg (fun f => Sh.Hom.pt f p ((wrap h A (n+1)).pt p w a))
      (c.natural (n+1) (A.killed (n+1)) hn (A.step n)).symm
    simp only [comp_val, wrap_step] at e
    refine e.trans ?_
    exact congrArg (fun f => Sh.Hom.pt f p _) (c.step n (A.killed n))

public lemma gust_natural (c : PointCycle π h) {B} (f : A.Hom B) :
    (gust A c).Comm (gust B c) (Wind h).id f ((f.image π 2).pull π) := by
  intro n p w a
  have e := congrArg (fun g => Sh.Hom.pt g p ((wrap h A n).pt p w a))
    (c.natural n (A.killed n) (B.killed n) (f.app n)).symm
  simp only [comp_val, wrap_map] at e
  exact e

public lemma gust_onto (c : PointCycle π h) {Z} {u : Z ⟶ X} (hu : AG.OpenImm u)
    (hl : ∀ n, ((A.pull u).obj n).FinLisse) :
    ((gust A c).tensorLift.pull u).Surjective := by
  intro n p x
  obtain ⟨f,hf⟩ := c.onto n (A.killed n) hu (hl n) p x
  obtain ⟨w,a,rfl⟩ := wrap_onto h A n (p.map u) f
  exact ⟨_,((gust A c).tensorLift_tmul n (p.map u) w a).trans hf⟩

end Wind
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
