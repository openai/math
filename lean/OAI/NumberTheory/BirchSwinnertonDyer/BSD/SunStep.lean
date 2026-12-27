module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.StepPeer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Stepping the hard Betti row

For a window step with precision passage, `Vault` data say a pair of
(word slot) endpoints has matching data and a transaction in rational
coefficients. It yields a hard transaction. These transactions apply
compatibly to even **hard-only** slot restriction by going back to
the uncut projection and cancelling high.

We apply this to prove that the hard Betti operations match across
windows. Compare on a pin long enough to kill on both sides; then
cancel high again.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Filter _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

/-! ## High epimorphisms -/

namespace P2.RayData

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {A B : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]

variable {X Y Z : Sh I T C}

def Surges (r : RayData I A T) (f : X ⟶ Y) : Prop :=
  ∀ᶠ t in r.high, Epi ((Γmap f).app t)

variable {r : RayData I A T} {s : RayData J B U}

omit [LinearOrder I] [IsOrderedAddMonoid A] [IsDirectedOrder A] in
lemma Surges.tail {g : Y ⟶ Z} (f : X ⟶ Y) (h : r.Surges (f ≫ g)) :
    r.Surges g := by
  filter_upwards [h] with t ht
  rw [Γmap_comp, NatTrans.comp_app] at ht
  exact epi_of_epi ((Γmap f).app t) _

omit [IsOrderedAddMonoid A] [IsDirectedOrder A] in
lemma Surges.push {f : X ⟶ Y} (h : r.Surges f) (F : C ⥤ D)
    [PreservesFiniteColimits F] [PreservesFiniteLimits F] :
    r.Surges ((Sh.push F).map f) := by
  filter_upwards [h] with t ht
  have h' := (Txn.natRel_push F f).comm t
  have : Epi (F.map ((Γmap f).app t) ≫ ((Txn.push F Y).app t).hom) := by infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ this h'.symm

variable {X' Y' Z' : Sh J U D} {F : C ⥤ D} {τ : TMap T U}
variable {R : Txn F τ X X'} {S : Txn F τ Y Y'} {P : Txn F τ Z Z'}

lemma Surges.through [PreservesFiniteColimits F] {f : X ⟶ Y} (h : r.Surges f)
    (u : τ.Rays r s) (w : s.IsWeak Z')
    {f' : X' ⟶ Y'} (a : R.NatRel S f f')
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (b : R.NatRel P (f ≫ g) (f' ≫ g')) :
    S.NatRel P g g' := by
  apply Txn.natRel_high u w
  filter_upwards [h] with t ht
  rw [← cancel_epi (F.map ((Γmap f).app t)),
    ← F.map_comp_assoc, ← NatTrans.comp_app, ← Γmap_comp, b.comm,
    ← Category.assoc (F.map _), a.comm, Category.assoc, Γmap_comp, NatTrans.comp_app]

end P2.RayData

namespace P4.WX

variable {C : Context} {W V : WX C} {N : W.α → ℝ} {M : V.α → ℝ}
variable {ps : List (Cut W.T)}
variable {x y : W.α → Wrd W.I}

local notation "AQ" => Glass.rat C.R

lemma stoneπ_surges (hx : (W.shelf ps x).BlankG AQ) :
    W.rays.Surges (W.stoneπ N ps x) :=
  RayData.Surges.push (RayData.Surges.push
    (hx.regular.epi_high hx.ambient.conc_high) _) _

lemma Chisel.surge {cs} (a : W.Chisel N cs ps) (hx : (W.shelf ps x).BlankG AQ) :
    W.rays.Surges (a.edge hx.valid) := by
  refine RayData.Surges.tail (W.stoneπ N cs x) ?_
  rw [Chisel.stoneπ_edge]
  exact stoneπ_surges hx

namespace Step

variable {qs : List (Cut V.T)}
variable {x' y' : V.α → Wrd V.I}

structure Vault (s : W.Step V) (ps qs) (x x') : Prop where
  src : (W.shelf ps x).BlankG AQ
  tgt : (V.shelf qs x').BlankG AQ
  sync : s.MatchTray (W.shelf ps x) (V.shelf qs x')

variable {s : W.Step V}

namespace Vault

variable (a : s.Vault ps qs x x')

abbrev slab :=
  s.slotTxnG a.src a.tgt a.sync

variable (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))

/-- Precision transaction of a matched slot. -/
abbrev hard : Txn (Obj.change h.p) s.tm (W.stone N ps x) (V.stone M qs x') :=
  s.txnPrec h a.slab a.src.pm a.tgt.pm

abbrev ambient : Txn (Obj.change h.p) s.tm (W.XPrec N x) (V.XPrec M x') :=
  s.txnPrec h (s.txnToG AQ a.src.valid a.sync.w) a.src.ambient a.tgt.ambient

lemma natPrec {X Y : W.RatSh} {X' Y' : V.RatSh}
    {p : Txn (Obj.change (s.pullG AQ)) s.tm X X'}
    {q : Txn (Obj.change (s.pullG AQ)) s.tm Y Y'}
    (u : IsPMat W.rays X) (u' : IsPMat V.rays X')
    (v : IsPMat W.rays Y) (v' : IsPMat V.rays Y')
    {f g} (r : p.NatRel q f g) :
    (s.txnPrec h p u u').NatRel (s.txnPrec h q v v')
      ((W.shPrec N).map f) ((V.shPrec M).map g) :=
  (r.render u u' s.rays s.toArchIso v v').render
    (W.pm_shArch u) (V.pm_shArch u') s.rays (s.mistIso h)
    (W.pm_shArch v) (V.pm_shArch v')

lemma hard_nat {cs ds} (b : s.Vault cs ds y y')
    {f : _} {g : _} (r : a.slab.NatRel b.slab f g) :
    (a.hard h).NatRel (b.hard h) ((W.shPrec N).map f) ((V.shPrec M).map g) :=
  natPrec h _ _ _ _ r

lemma hard_π :
    (a.ambient h).NatRel (a.hard h) (W.stoneπ N ps x) (V.stoneπ M qs x') :=
  natPrec h _ _ _ _ (s.slotTxnG_π a.src a.tgt a.sync)

lemma hard_edge {cs ds} (b : s.Vault cs ds x x')
    (m : W.Chisel N ps cs) (n : V.Chisel M qs ds) :
    (a.hard h).NatRel (b.hard h) (m.edge a.src.valid) (n.edge a.tgt.valid) := by
  refine (stoneπ_surges a.src).through s.rays (b.tgt.pmPrec M).toIsWeak (a.hard_π h) ?_
  rw [Chisel.stoneπ_edge, Chisel.stoneπ_edge]
  exact b.hard_π h

lemma slab_eval (b : s.Vault ps qs y y')
    {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (x' i) (y' i)}
    (hf : W.station.Has ps 0 f)
    (hg : V.station.Has qs 0 g)
    (m : s.Matches ps qs f g) :
    a.slab.NatRel b.slab (W.evalG0 AQ ps f) (V.evalG0 AQ qs g) := by
  exact (m.rel_evalG AQ hf hg a.sync b.sync (by simp)).nat

end Vault

/-- Pin span under step. -/
abbrev sunMove (s : W.Step V) (t : W.SunSpan) : V.SunSpan :=
  ⟨s.ctrl t.val, fun i => t.prop (s.r i)⟩

lemma sunMatch (s : W.Step V) (t : W.SunSpan) (r : W.I) :
    s.tm.cut (W.sunCut r t) = V.sunCut (s.e r) (s.sunMove t) :=
  s.tm_pinCut ..

/-- Some pin kills on both windows in these slots. -/
def Horizon (s : W.Step V) (N : W.α → ℝ) (M : V.α → ℝ)
    (ps : List (Cut W.T)) (qs : List (Cut V.T)) (r : W.I) : Prop :=
  ∃ t : W.SunSpan,
    W.Chisel N ((Gate.arch r t).cuts W.dial) ps ∧
    V.Chisel M ((Gate.arch (s.e r) (s.sunMove t)).cuts V.dial) qs

namespace Vault

variable (a : s.Vault ps qs x x')
variable (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))
variable {r : W.I}

include a in
lemma sun (t : W.SunSpan) (r : W.I) :
    s.Vault ((Gate.arch r t).cuts W.dial)
      ((Gate.arch (s.e r) (s.sunMove t)).cuts V.dial) x x' where
  src := (gate_slot (Gate.wf_arch ..) a.src.valid).wxBlank.push AQ
  tgt := (gate_slot (Gate.wf_arch ..) a.tgt.valid).wxBlank.push AQ
  sync := ⟨a.sync.w, List.Perm.of_eq (congrArg (fun c => [c]) (s.sunMatch ..))⟩

lemma hard_ink (b : s.Vault ps qs y y')
    (long : s.Horizon N M ps qs r)
    {f : W.SunInk r x y} {g : V.SunInk (s.e r) x' y'}
    (hf : f.Good) (hg : g.Good)
    (m : ∀ i p l, g.mat i p l ≍ f.mat (s.r i) p (l ∘ s.e)) :
    (a.hard h).NatRel (b.hard h) (f.arrow N ps) (g.arrow M qs) := by
  obtain ⟨t,c,d⟩ := long
  refine (c.surge a.src).through s.rays (b.tgt.pmPrec M).toIsWeak
    ((a.sun t r).hard_edge h a c d) ?_
  rw [hf.edge_from ⟨t, c⟩, hg.edge_from ⟨_, d⟩]
  simp only [Gnomon.gate]
  refine Txn.NatRel.pasteComp
    ((a.sun t r).hard_nat h (b.sun t r) ?_)
    ((b.sun t r).hard_edge h b c d)
  refine slab_eval _ _ (hf.works t).has (hg.works (s.sunMove t)).has
    (.of_works (hf.works _) (hg.works _) (fun _ => rfl) ?_)
  intro i p l _
  rw [← hf.matrix t, ← hg.matrix (s.sunMove t)] at m
  exact m ..

end Vault

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))

lemma hard_bar {r : W.I} (B : Primary) (k)
    (l : W.b.Light) (l' : V.b.Light)
    {c} (hc : Lin W.b.u c) {d} (hd : Lin V.b.u d)
    (a : s.Vault ps qs (W.postWord r B c) (V.postWord (s.e r) B d))
    (b : s.Vault ps qs 1 1)
    (long : s.Horizon N M ps qs r) :
    (a.hard h).NatRel (b.hard h)
      (W.bar N ps r B c k) (V.bar M qs (s.e r) B d k) :=
  a.hard_ink h b long (W.good_bar l r B hc k) (V.good_bar l' _ B hd k)
    (fun _ _ _ => HEq.rfl)

lemma hard_zone {r : W.I} (φ) (a : s.Vault ps qs 1 1)
    (long : s.Horizon N M ps qs r) :
    (a.hard h).NatRel (a.hard h)
      (W.zone N ps r φ) (V.zone M qs (s.e r) φ) :=
  a.hard_ink h a long (W.good_zone r φ) (V.good_zone _ φ)
    (fun _ _ _ => HEq.rfl)

/-! ## A bead -/

variable (s)
open Bead

lemma bead_horizon (w : W.Radiant N) (v : V.Radiant M)
    (decr : ∀ i, M i ≤ N (s.r i))
    (r : W.I) (k : Spec) (τ : ℕ)
    (h₁ : W.beadCut w.light r k τ ∈ ps)
    (h₂ : V.beadCut v.light (s.e r) k τ ∈ qs) :
    s.Horizon N M ps qs r := by
  refine ⟨w.span k, w.bead_chisel r k τ h₁ _ (fun _ => le_rfl),
    v.bead_chisel _ k τ h₂ _ (fun i => ?_)⟩
  exact mul_le_mul_of_nonneg_left (decr i) (k.beamCost_pos C).le

lemma bead_vault (l : W.b.Light) (l' : V.b.Light)
    (r : W.I) (k : Spec) (τ : ℕ) (u : Wrd Unit) :
    s.Vault [W.beadCut l r k τ] [V.beadCut l' (s.e r) k τ]
      (fun _ => u.reaxis fun _ => r) (fun _ => u.reaxis fun _ => s.e r) where
  src := W.beadTray_blankG l r k u τ W.loose_rat
  tgt := V.beadTray_blankG l' (s.e r) k u τ V.loose_rat
  sync := s.match_beadTray ..

end Step
end P4.WX

/-! ## Gauge readings -/

namespace P4.WX

variable {C : Context} {W V : WX C}
variable {a b c : W.vpG (Glass.rat C.R)} {X Y Z : W.RatSh} {d e f : W.T}

variable (N : W.α → ℝ)

abbrev SunGauge (W : WX C) (X : W.RatSh) d (a : W.vpG (Glass.rat C.R)) :=
  RepAt X d a

/-- Hard sections. -/
abbrev foil (W : WX C) (N) (X : W.RatSh) (d : W.T) :=
  (Γ ((W.shPrec N).obj X)).obj d

/-- VP real arrows. -/
abbrev RayHom (W : WX C) (a b : W.vpG (Glass.rat C.R)) :=
  W.toReal.obj a ⟶ W.toReal.obj b

abbrev polish (r : W.SunGauge X d a) : RepBy (W.foil N X d) ((W.toPrec N).obj a) :=
  (r.viaPush W.toArch).viaPush (W.mist N)

/-- A hard section arrow matches a real VP arrow. -/
def Gleam (r : W.SunGauge X d a) (s : W.SunGauge Y e b)
    (i : W.foil N X d ⟶ W.foil N Y e) (g : W.RayHom a b) : Prop :=
  (polish N r).Rel (polish N s) i (W.portray N g)

variable {N}

namespace Gleam

variable {r : W.SunGauge X d a} {s : W.SunGauge Y e b} {u : W.SunGauge Z f c}
variable {i i' : W.foil N X d ⟶ W.foil N Y e} {g g' : W.RayHom a b}

lemma rel (h : Gleam N r s i g) : (polish N r).Rel (polish N s) i (W.portray N g) := h

lemma send (h : Gleam N r s i g) :
    (polish N r).send (polish N s) i = W.portray N g := h.rel.send

lemma of_send (h : (polish N r).send (polish N s) i = W.portray N g) :
    Gleam N r s i g :=
  (RepBy.send_eq ..).mp h

lemma exists_real (r : W.SunGauge X d a) (s : W.SunGauge Y e b)
    (i : W.foil N X d ⟶ W.foil N Y e) :
    ∃ g, Gleam N r s i g :=
  (W.portray_surjective N ((polish N r).send (polish N s) i)).elim
    fun _ h => ⟨_, of_send h.symm⟩

lemma id : Gleam N r r (𝟙 _) (𝟙 _) := by
  apply of_send
  rw [portray_id, RepBy.send_id]

lemma comp {j : W.foil N Y e ⟶ W.foil N Z f} {k : W.RayHom b c}
    (hi : Gleam N r s i g) (hj : Gleam N s u j k) :
    Gleam N r u (i ≫ j) (g ≫ k) := by
  rw [Gleam, portray_comp]
  exact hi.rel.comp hj.rel

lemma zero : Gleam N r s 0 0 := by
  apply of_send
  rw [portray_zero, RepBy.send_zero]

lemma add (h : Gleam N r s i g) (h' : Gleam N r s i' g') :
    Gleam N r s (i+i') (g+g') := by
  rw [Gleam, portray_add]
  exact h.rel.add h'.rel

lemma sum {ι : Type*} [Fintype ι]
    {i : ι → (W.foil N X d ⟶ W.foil N Y e)} {g : ι → W.RayHom a b}
    (h : ∀ t, Gleam N r s (i t) (g t)) :
    Gleam N r s (∑ t, i t) (∑ t, g t) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert t _ ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h t).add ih

lemma unique (h : Gleam N r s i g) (h' : Gleam N r s i g') :
    W.portray N g = W.portray N g' :=
  h.send.symm.trans h'.send

lemma eq (h : Gleam N r s i g) (h' : Gleam N r s i' g) : i = i' :=
  ((polish N r).send_inj (polish N s)).mp (h.send.trans h'.send.symm)

lemma replace (h : Gleam N r s i g) (k : W.portray N g = W.portray N g') :
    Gleam N r s i g' :=
  of_send (h.send.trans k)

variable (N)

lemma paid {t} (z : Sat X Y t) (le : d + t ≤ e) {v}
    (h : r.Rel s (z.Γ.app d e le) v) :
    Gleam N r s ((paidSat N z).Γ.app d e le) (W.toReal.map v) := by
  apply of_send
  change ((r.viaPush W.toArch).viaPush (W.mist N)).send ((s.viaPush W.toArch).viaPush (W.mist N))
    (((z.push W.changeArch).push (W.changeMist N)).Γ.app d e le) = _
  rw [RepBy.viaPush_sat, RepBy.viaPush_sat, h.send]
  rfl

lemma pushed {s : W.SunGauge Y d b} (z : X ⟶ Y) {v}
    (h : r.Rel s ((Γmap z).app d) v) :
    Gleam N r s ((Γmap ((W.shPrec N).map z)).app d) (W.toReal.map v) := by
  obtain ⟨t, rfl⟩ : ∃ t : Sat X Y 0, t.nat = z := ⟨_, Sat.nat_ofNat _⟩
  rw [← paid_nat]
  exact paid N t (add_zero d).le h

lemma go {s : W.SunGauge X e b} (le : d ≤ e) {v}
    (h : r.Rel s ((Γ X).map (homOfLE le)) v) :
    Gleam N r s ((Γ _).map (homOfLE le)) (W.toReal.map v) :=
  paid N (.id X) (by rwa [add_zero]) h

end Gleam

namespace Step

local notation "ρ" => Glass.rat C.R
-- avoid notation inside variable binders

variable (p : W.Step V) {M : V.α → ℝ}
variable (h : (W.arch.atPrec N).Pass p.r (V.arch.atPrec M))

lemma iso_polish {X' : V.RatSh} (hx : IsPMat W.rays X) (hx' : IsPMat V.rays X')
    (t : Txn (Obj.change (p.pullG ρ)) p.tm X X')
    (r : W.SunGauge X d a) :
    (p.txnPrec h t hx hx').repIso (polish N r) (polish M (r.viaTxn t)) =
      (p.toPrecIso h).app a := by
  refine (p.repIso_txnPrec h t hx hx' r (r.viaTxn t)).trans ?_
  rw [Txn.repIso_viaTxn, Functor.mapIso_refl]
  exact Iso.trans_refl _

lemma gleam_pull {X' Y' : V.RatSh} {hx : IsPMat W.rays X} {hx' : IsPMat V.rays X'}
    {hy : IsPMat W.rays Y} {hy' : IsPMat V.rays Y'}
    {t : Txn (Obj.change (p.pullG ρ)) p.tm X X'}
    {u : Txn (Obj.change (p.pullG ρ)) p.tm Y Y'}
    {r : W.SunGauge X d a} {s : W.SunGauge Y e b}
    {i : W.foil N X d ⟶ W.foil N Y e} {g : W.RayHom a b}
    (hi : Gleam N r s i g)
    {j}
    (sq : (Obj.change h.p).map i ≫ ((p.txnPrec h u hy hy').app e).hom =
      ((p.txnPrec h t hx hx').app d).hom ≫ j) :
    Gleam M (r.viaTxn t) (s.viaTxn u) j (p.pullReal g) := by
  apply Gleam.of_send
  have k := Txn.repIso_sq _ _ (polish N r) (polish N s)
    (polish M (r.viaTxn t)) (polish M (s.viaTxn u)) sq
  rw [p.iso_polish, p.iso_polish, hi.send] at k
  exact (cancel_epi ((p.toPrecIso h).app a).hom).mp (k.symm.trans (p.portray_pull h g))

end Step

abbrev Gem (W : WX C) (ps x d a) :=
  W.SunGauge (W.stage (.rat _) ps x) d a

variable {ps qs : List (Cut W.T)} {x y : W.α → Wrd W.I}

abbrev Shine (N) (r : W.Gem ps x d a) (s : W.Gem qs y d b)
    (i : W.stone N ps x ⟶ W.stone N qs y) :=
  Gleam N r s ((Γmap i).app d)

namespace Step.Vault

variable {p : W.Step V} {M : V.α → ℝ}
variable {ps' qs' : List (Cut V.T)} {x' y' : V.α → Wrd V.I} {d' : V.T}

variable (A : p.Vault ps ps' x x')

abbrev gem (ed : p.tm d = d') (r : W.Gem ps x d a) :
    V.Gem ps' x' d' ((p.pullG _).obj a) :=
  p.stepRep A.src A.tgt (A.sync.box ed) r

lemma gem_rfl (r : W.Gem ps x d a) :
    A.gem rfl r = r.viaTxn A.slab := by
  change (r.change (p.pullG _)).pre (A.slab.appTo rfl).symm = _
  rw [Txn.appTo_rfl]
  rfl

/-- Read a slot NatRel through gauges which matched already on the
rational step; the result matches also in precision. -/
lemma shine (B : p.Vault qs qs' y y')
    (h : (W.arch.atPrec N).Pass p.r (V.arch.atPrec M))
    (ed : p.tm d = d')
    {r : W.Gem ps x d a} {s : W.Gem qs y d b} {r' s'}
    (er : A.gem ed r = r') (es : B.gem ed s = s')
    {i j g}
    (m : (A.hard h).NatRel (B.hard h) i j)
    (hi : Shine N r s i g) :
    Shine M r' s' j (p.pullReal g) := by
  subst d' r' s'
  rw [gem_rfl, gem_rfl]
  exact p.gleam_pull h hi (m.comm d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.Vault
