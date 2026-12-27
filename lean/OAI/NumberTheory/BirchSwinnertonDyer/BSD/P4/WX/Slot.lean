module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HardStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Render
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Slots at precision

Our convention: use the tray slot on the rational glass; push
via `W.toArch` to the exact arch matrices; then push via `W.mist N`
to precision. Comparisons from a window step transfer through this tower.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log P3.Vol

/-! ## Pointedness on realization -/

section

-- Instance specifically for the AQ-to-real coefficient change followed by realization.
open P3
universe u
variable {I : Type} {P : Probe.{u}} [P.Saturated] {X : Lat P} {Y : Ban ℝ P}
variable {L : Plot X.AQ} {L' : Plot (End Y)} {b : Budget I}
  {S : I → Subring X.AQ} {S' : I → Subring (End Y)}
  {C : Control (fun _ : I => End Y)} [C.Exact]
  (F : PlotHom L L') (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)
  (h : L'.Trivialization b S' C)

instance : Vec.Push (F.vp hs ⋙ h.realize) :=
  Vec.pushComp (F.vp hs) h.realize

instance [C.SeqDetect] : Vec.SpanPush (F.vp hs ⋙ h.realize) :=
  Vec.spanPush_comp (F.vp hs) h.realize

end

variable {C : Context} (W : WX C)

/-! ## Coefficient changes -/

/-- Reduce exact matrices to hard precision. -/
abbrev mist (N : W.α → ℝ) : W.arch.Cat ⥤ (W.arch.atPrec N).Cat :=
  (W.arch.atPrec N).toPrec

abbrev changeArch := Obj.change W.toArch

abbrev changeMist (N : W.α → ℝ) := Obj.change (W.mist N)

/-- Rational sheaves. -/
abbrev RatSh := Sh W.I W.T (Obj (W.vpG (.rat _)))

/-- Arch sheaves. -/
abbrev ArchSh := Sh W.I W.T (Obj W.arch.Cat)

/-- Precision sheaves. -/
abbrev PrecSh (N : W.α → ℝ) := Sh W.I W.T (Obj (W.arch.atPrec N).Cat)

abbrev shArch : W.RatSh ⥤ W.ArchSh := Sh.push W.changeArch

abbrev shMist (N : W.α → ℝ) : W.ArchSh ⥤ W.PrecSh N :=
  Sh.push (W.changeMist N)

abbrev shPrec (N : W.α → ℝ) : W.RatSh ⥤ W.PrecSh N :=
  { W.shArch ⋙ W.shMist N with
    obj := fun X => (W.shMist N).obj (W.shArch.obj X)
    map := fun f => (W.shMist N).map (W.shArch.map f) }

lemma shPrec_def (N) : W.shPrec N = W.shArch ⋙ W.shMist N := rfl

lemma pm_shArch {X : W.RatSh} (h : IsPMat W.rays X) : IsPMat W.rays (W.shArch.obj X) :=
  h.change _

lemma pm_shMist (N) {X : W.ArchSh} (h : IsPMat W.rays X) :
    IsPMat W.rays ((W.shMist N).obj X) :=
  h.change _

lemma pm_shPrec (N) {X : W.RatSh} (h : IsPMat W.rays X) :
    IsPMat W.rays ((W.shPrec N).obj X) :=
  W.pm_shMist N (W.pm_shArch h)

lemma vec_toArch {x : W.vpG (.rat _)} (v : Vec x) :
    Vec.push W.toArch v = Vec.push W.arch.realize (Vec.push W.toReal v) := rfl

/-! ## Slots via rational glass -/

variable {W}

namespace Tray

variable (x : W.Tray)

/-- Arch incarnation of the rational slot. -/
abbrev slotArch := W.shArch.obj (x.slotG (.rat _))

/-- Precision incarnation. -/
abbrev slotPrec (N : W.α → ℝ) := (W.shMist N).obj x.slotArch

abbrev txnArch :
    Txn W.changeArch (TMap.id _) (x.slotG (.rat _)) x.slotArch :=
  Txn.push _ _

abbrev txnMist (N : W.α → ℝ) :
    Txn (W.changeMist N) (TMap.id _) x.slotArch (x.slotPrec N) :=
  Txn.push _ _

variable {x}

lemma BlankG.pmArch (h : x.BlankG (.rat _)) : IsPMat W.rays x.slotArch :=
  h.pm.change W.toArch

lemma BlankG.pmPrec (h : x.BlankG (.rat _)) (N) : IsPMat W.rays (x.slotPrec N) :=
  h.pmArch.change (W.mist N)

end Tray

namespace Box

variable (x : W.Box)

abbrev secArch := (Γ x.slotArch).obj x.d

abbrev secPrec (N : W.α → ℝ) := (Γ (x.slotPrec N)).obj x.d

lemma SoundG.concArch {x : W.Box} (h : x.SoundG (.rat _)) :
    Concentrated x.slotArch x.d :=
  x.txnArch.conc h.conc

lemma SoundG.concPrec {x : W.Box} (h : x.SoundG (.rat _)) (N) :
    Concentrated (x.slotPrec N) x.d :=
  (x.txnMist N).conc h.concArch

end Box

/-! ## Step comparisons -/

namespace Step

variable {V : WX C} (s : W.Step V)

lemma toArchIso_vec {x : W.vpG (.rat _)} (v : Vec x) :
    (Vec.push s.archPass.p (Vec.push W.toArch v)).ap (s.toArchIso.hom.app _) =
      Vec.push V.toArch (Vec.push (s.pullG (.rat _)) v) :=
  s.archPass.realizeIso_vec (Vec.push W.toReal v)

section
variable {X : W.RatSh} {Y : V.RatSh}
variable (p : Txn (Obj.change (s.pullG (.rat _))) s.tm X Y)
  (hx : IsPMat W.rays X) (hy : IsPMat V.rays Y)

abbrev txnArch :
    Txn (Obj.change s.archPass.p) s.tm (W.shArch.obj X) (V.shArch.obj Y) :=
  p.render hx hy s.rays s.toArchIso

lemma txnArch_pt (x : Pt X) :
    (s.txnArch p hx hy).pt ((Txn.push W.changeArch X).pt x) =
      (Txn.push V.changeArch Y).pt (p.pt x) :=
  p.render_pt hx hy s.rays _ (s.toArchIso_vec _) x

lemma repIso_txnArch {d : W.T} {x : W.vpG (.rat _)} {y : V.vpG (.rat _)}
    (rx : RepAt X d x) (ry : RepAt Y (s.tm d) y) :
    (s.txnArch p hx hy).repIso (rx.viaPush W.toArch) (ry.viaPush V.toArch) =
      s.toArchIso.app x ≪≫ V.toArch.mapIso (p.repIso rx ry) :=
  p.repIso_render hx hy s.rays s.toArchIso rx ry

end

variable {N : W.α → ℝ} {M : V.α → ℝ}
  (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))

def mistIso : W.mist N ⋙ h.p ≅ s.archPass.p ⋙ V.mist M :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((h.p_toPrec_map f).trans (Category.id_comp _).symm)

lemma mistIso_app (x : W.arch.Cat) : (s.mistIso h).app x = Iso.refl _ := rfl

lemma mistIso_vec {x : W.arch.Cat} (v : Vec x) :
    (Vec.push h.p (Vec.push (W.mist N) v)).ap ((s.mistIso h).hom.app _) =
      Vec.push (V.mist M) (Vec.push s.archPass.p v) :=
  (Vec.ap_id _).trans (h.vec_toPrec v)

section
variable {X : W.ArchSh} {Y : V.ArchSh}
variable (p : Txn (Obj.change s.archPass.p) s.tm X Y)
  (hx : IsPMat W.rays X) (hy : IsPMat V.rays Y)

abbrev txnMist :
    Txn (Obj.change h.p) s.tm ((W.shMist N).obj X) ((V.shMist M).obj Y) :=
  p.render hx hy s.rays (s.mistIso h)

lemma txnMist_pt (x : Pt X) :
    (s.txnMist h p hx hy).pt ((Txn.push (W.changeMist N) X).pt x) =
      (Txn.push (V.changeMist M) Y).pt (p.pt x) :=
  p.render_pt hx hy s.rays _ (s.mistIso_vec h _) x

lemma repIso_txnMist {d : W.T} {x : W.arch.Cat} {y : V.arch.Cat}
    (rx : RepAt X d x) (ry : RepAt Y (s.tm d) y) :
    (s.txnMist h p hx hy).repIso (rx.viaPush (W.mist N)) (ry.viaPush (V.mist M)) =
      (V.mist M).mapIso (p.repIso rx ry) :=
  (p.repIso_render hx hy s.rays (s.mistIso h) rx ry).trans (Iso.refl_trans _)

end

variable {X : W.RatSh} {Y : V.RatSh}
variable (p : Txn (Obj.change (s.pullG (.rat _))) s.tm X Y)
  (hx : IsPMat W.rays X) (hy : IsPMat V.rays Y)

/-- Render a step comparison from rational to precision. -/
abbrev txnPrec :
    Txn (Obj.change h.p) s.tm ((W.shPrec N).obj X) ((V.shPrec M).obj Y) :=
  s.txnMist h (s.txnArch p hx hy) (W.pm_shArch hx) (V.pm_shArch hy)

lemma repIso_txnPrec {d : W.T} {x : W.vpG (.rat _)} {y : V.vpG (.rat _)}
    (rx : RepAt X d x) (ry : RepAt Y (s.tm d) y) :
    (s.txnPrec h p hx hy).repIso
        ((rx.viaPush W.toArch).viaPush (W.mist N))
        ((ry.viaPush V.toArch).viaPush (V.mist M)) =
      (s.toPrecIso h).app x ≪≫ (V.toPrec M).mapIso (p.repIso rx ry) := by
  unfold txnPrec
  rw [repIso_txnMist, repIso_txnArch]
  exact (V.mist M).mapIso_trans _ (V.toArch.mapIso _)

end Step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
