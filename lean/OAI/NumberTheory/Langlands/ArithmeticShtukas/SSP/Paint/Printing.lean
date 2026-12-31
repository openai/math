module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.EmbStamp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session.CutRoll
import OAI.NumberTheory.Langlands.AcReassociation

public section

noncomputable section

/-!
## Print from Pin exposure

Weft to a gate pin; the through equation descends from placement on
graphs avoiding the pad.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
namespace Paint

open Filter Session
open WireSys LatticeModifications.Pins Probability.Langlands.Amal
open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {S : Store.{0}} {W : Stock A S} {C : ChartBook S} {K : PackOn C A}
    {G : (ofCategory A).Amplifier K W.sys}
    {Λ : Type} {x : Tuple Λ B}
    {T : Store.{0}} {V : Stock B T} [V.Sound] {g : Gate W V}
    (b : Banner g.j x G)
    [Serre.Available.{0}] {Δ : Type} {D : UFrame Δ} {v : V.F.Scales 1}
    (p : Session D V v)
    (e : Weft D b.Z.sys (fun _ => V.sys.pull g.j))

private abbrev ink : b.Z.port.Emb (p.via g.j).port :=
  e.emb (p.cutUL g.j)

private abbrev pin := Stock.Fuse.ofEmb (ink b p e)

private theorem move_pin (m n)
    (h : ∀ {X} {f : b.Z.sys.pred X} {k : Δ → (V.sys.pull g.j).pred X},
      e.link f k → e.link (shift b.Z m f) (fun i => shift (V.pull g.j) n (k i)))
    {X Y} (f : b.Z.arr X Y) :
    p.stock.stored.move (D.cls fun _ => n) ((pin b p e).map f) =
      (pin b p e).map (b.Z.stored.move m f) := by
  rw [← p.stock.pull_move (toDiag D g.j)]
  refine move_emb (ink b p e) m _ ?_ f
  intro X a
  obtain ⟨k,hk⟩ := e.has a
  unfold ink
  rw [e.emb_eq _ hk,e.emb_eq _ (h hk)]
  exact p.cls_move g.j X _ k

private theorem pin_link {X Y} (f : b.Z.arr X Y) (k : Δ → (V.pull g.j).arr X Y)
    (h : e.link (stamp b.Z f) (fun i => stamp (V.pull g.j) (k i))) :
    (pin b p e).map f = p.roll (toDiag D g.j X) (toDiag D g.j Y) k := by
  apply stamp_inj (p.via g.j)
  unfold pin ink
  rw [← stamp_emb,e.emb_eq _ h]
  exact p.cls_graph g.j X Y k

private abbrev gate : Gate b.Z p.stock := ⟨toDiag D g.j,pin b p e⟩

omit [V.Sound] [Serre.Available] [Abel A] [Measured A] [TensorMeasured A] [TensorMeasured B] in
private theorem prints_shift (d : T.Region) (y : Tuple Λ B)
    (f : Λ → (V.pull g.j).arr (tUnit A) (tUnit A)) (h : Prints V d y f) :
    Prints V d y (fun l =>
      V.F.map g.j.unit.hom ≫ₐ f l ≫ₐ V.F.map g.j.unit.inv) := by
  obtain ⟨S,t,i,hS,hf,hs,hi⟩ := h
  refine ⟨S,t,i.trans (V.F.iso g.j.unit.symm),hS,hf,
    hs.seq (V.stored.supports_passive d _),fun l => ?_⟩
  change _ ≫ₐ i.hom ≫ₐ V.F.map g.j.unit.inv =
    (i.hom ≫ₐ V.F.map g.j.unit.inv) ≫ₐ _
  rw [raₐ% hi,Mor.seq_assoc,← raₐ% AF.map_seq,IsoA.inv_hom,AF.map_aid,Mor.aid_seq]

private theorem send_link (f : Shelf b.Z) (k : Δ → Shelf (V.pull g.j))
    (h : e.link (stamp b.Z f) (fun i => stamp (V.pull g.j) (k i))) :
    entry p (fun i => V.F.map g.j.unit.hom ≫ₐ k i ≫ₐ V.F.map g.j.unit.inv) =
      (gate b p e).send f := by
  apply (p.stock.F.map_isIso (gate b p e).j.unit.hom_isIso).cancel_right.mp
  have hu : (gate b p e).j.unit.hom = (Stack D B).map _ _ (fun _ => g.j.unit.hom) := by
    change (D.rankedDiagT B).unit.hom ≫ₐ (D.rankedDiag B).map g.j.unit.hom = _
    erw [D.rankedDiagT_unit,IsoA.refl_hom,Mor.aid_seq,D.rankedDiag_map]
    rfl
  have hf : (gate b p e).map f = p.roll _ _ k := pin_link b p e f k h
  erw [Gate.send_unit,hu,p.raw,hf,p.entry_roll,← p.roll_seq,← p.roll_seq]
  exact p.congr _ _ fun i => by
    change (_ ≫ₐ k i ≫ₐ V.F.map g.j.unit.inv) ≫ₐ V.F.map g.j.unit.hom = _
    erw [Mor.seq_assoc,Mor.seq_assoc,← AF.map_seq,IsoA.inv_hom,AF.map_aid,Mor.seq_aid]

theorem printers [Stock.StepLaw] {μ : S.Move → T.Move} {core : S.Region}
    (H : (ofCategory B).Amplifier (K.after g.j) V.sys)
    (banner : ∀ x : Tuple Λ B, len B x.obj = 1 → Nonempty (Banner g.j x G))
    (d : T.Region) (bank : T.Bank d)
    (fixed : ∀ n, S.Agree core n 1 → T.Agree d (μ n) 1)
    (moves : ∀ n, Matches H n (μ n))
    (away : ∀ {X Y} (f : W.arr X Y), V.stored.Supports dᶜ (g.map f))
    (placed : ∀ {X Y} (f : W.arr X Y),
      Placed G H (stamp W f)
        (stamp (W := V.pull g.j) (X := X) (Y := Y) (g.map f))) :
    Printers g μ core v Λ := by
  intro x hx
  obtain ⟨b⟩ := banner x hx
  obtain ⟨Δ,D,hD,e,hm,hp,ht⟩ := b.exposure V H d bank
  let p : Session D V v := Stock.step _ _ _
  let m : Medal Λ (g.seq (Gate.diag p)) (yearMove D μ) core :=
    { κ := b.κ
      Z := b.Z
      sound := b.sound
      add := add b
      pin := pin b p e
      perm := perm b
      z := b.z
      add_move := fun n m {_ _} f => add_move b n m f
      pin_move := fun n h _ _ f =>
        move_pin b p e (1,n) (μ n) (hm (moves n) (fixed n h)) f
      perm_fix := fun σ {_ _} f => perm_fix b σ f
      perm_one := perm_one b
      perm_mul := fun σ τ {_ _} f => perm_mul b σ τ f
      perm_move := fun σ r m {_ _} f => perm_move b σ r m f
      fixed := Paint.fixed b
      chain := by
        intro X Y f
        let a : (V.pull g.j).arr X Y := g.map f
        apply pin_link b p e _ (fun _ => a)
        unfold add
        rw [← stamp_emb]
        have h : (V.pull g.j).stored.Supports dᶜ a := by
          intro r s he
          rw [V.pull_move,V.pull_move]
          exact away f he
        exact hp _ _ (placed f) ((stamp_supports (V.pull g.j) _ a).mpr h) }
  refine ⟨Δ,D,hD,p,⟨m,d,bank,fixed,away,b.y,b.len_y,b.test_y,b.test,fun σ l {_ _} f => commute b σ l f,?_⟩⟩
  intro σ
  obtain ⟨f,hf,he⟩ := ht σ
  exact ⟨fun i l => V.F.map g.j.unit.hom ≫ₐ f i l ≫ₐ V.F.map g.j.unit.inv,
    fun l => send_link b p e ((perm b σ).map (b.z l)) (fun i => f i l) (hf l),
    he.mono fun i h => prints_shift (g := g) d _ (f i) h⟩

end Paint
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
