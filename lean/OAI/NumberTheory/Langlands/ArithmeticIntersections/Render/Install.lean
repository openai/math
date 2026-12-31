module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
public import OAI.NumberTheory.Langlands.WireSys.Over
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.WireSys.PullStrict
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Installing priced objects

As `Arith.Mirror.Install`, allowing a change of wire category.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

open Arith Elim
variable {R T : Arith} {D : Ac.{0}} [Tensor D]

private theorem reindex (G : TFun R.B D) (F : TFun D T.B) :
    (T.wireOver F).pull G = T.wireOver (G.seq F) := by
  change (T.wireSys.pull (F.seq T.genT)).pull G = T.wireSys.pull ((G.seq F).seq T.genT)
  rw [TFun.seq_assoc, ← WireSys.pull_seq]

private theorem lift [WireLiftAPI] [R.Trimmed]
    (F : TFun R.B T.B)
    (e : (R.wireOver (.id _)).Emb (T.wireOver F))
    (onto : e.Surjective)
    (d : ∀ (A) p, Bundle.d (F A) (e (X := A) p) = Bundle.d A p) :
    ∃ m : Map R T, m.Strong ∧ Nonempty (TI ((TFun.id _).seq m.bundleT) F) := by
  have es : (TFun.id R.B).EssSurj := fun A => ⟨A,⟨.refl _⟩⟩
  obtain ⟨s⟩ := WireLiftAPI.lift _ _ e es (fun _ _ => d _ _)
  refine ⟨s.m, (WireLiftAPI.strong_iff s es).mpr ?_, ⟨s.cmp⟩⟩
  intro A J t
  -- As Mirror tilts
  let f : (R.asBundle A).Cut → (T.asBundle (F A)).Cut := e.app (X := A)
  have onto : Function.Surjective f := onto (X := A)
  have d (p) : (T.asBundle (F A)).d (f p) = Bundle.d A p := d A p
  have fi (p q) : f (p ⊓ q) = f p ⊓ f q := e.app_inf (X := A) p q
  have fr (p) : T.rank (f p).obj = R.rank p.obj := e.rk_app (X := A) p
  change (T.asBundle (F A)).tiltSup (J.map (fun p => (p.1, f p.2))) t = _
  unfold Bundle.tiltSup
  rw [← onto.iSup_comp]
  simp only [d, List.map_map, Function.comp_def, ← fi, fr]
  rfl

/-- Install priced objects as bundles in a strong extension of the
starting arithmetic. -/
theorem install [WireLiftAPI] [WrapAPI] [R.Trimmed]
    [QLinear D] {S : Symbols D} {W : WireSys D} [W.Complete]
    {G : TFun R.B D} {P : Pricing S W} (hp : P.Full)
    (i : (R.wireOver (.id _)).EmbOver G W)
    (onto : ∀ A, Function.Surjective (i.app (X := A)))
    (d : ∀ (A) p, P.degree (S.base (G A)) (i p) = Bundle.d A p) :
    ∃ (T : Arith) (m : Map R T) (F : TFun D T.B),
      Full T ∧ Trimmed T ∧ m.Strong ∧ Nonempty (TI ((TFun.id _).seq m.bundleT) (G.seq F)) := by
  obtain ⟨T,hf,ht,⟨x⟩⟩ := WrapAPI.realize P hp
  let e := (WireSys.castEmb (reindex G x.F)).comp ((x.e.pull G).comp i.toEmb)
  have es : e.Surjective := by
    intro A p
    obtain ⟨q,hq⟩ := x.surj (X := G A) p
    obtain ⟨r,rfl⟩ := onto A q
    exact ⟨r,hq⟩
  obtain ⟨m,strong,cmp⟩ :=
    lift _ e es (fun A p => (x.d_base _ (i p)).trans (d A p))
  exact ⟨T,m,x.F,hf,ht,strong,cmp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
