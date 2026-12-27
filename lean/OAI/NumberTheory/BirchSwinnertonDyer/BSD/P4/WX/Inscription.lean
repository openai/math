module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chisel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# Hard precision certificates

A `Stele` is a suitable auxiliary integral slot, through which we certify
maps on a final slot in hard precision. Having *one* such auxiliary slot
accessible for all relevant operations lets us verify identities between
hard maps purely on matrices. In practice the final slot will be legs and
the auxiliary slot arch pins, perhaps also an edge.

* `Inscription`: matrix certificate for a Sat map
* `Inscribed`: zero-fee (sheaf Hom) version
* `Access`: the stele can use this gate

Used for hard Betti rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (W : WX C)

structure Stele (N : W.α → ℝ) (ps : List (Cut W.T)) where
  cuts : List (Cut W.T)
  chisel : W.Chisel N cuts ps
  slot ⦃x⦄ : W.Valid x → W.station.Slot cuts x
  keys : W.α → WKey W.I → Prop
  labels : W.α → (W.I → GQ) → Prop
  globalKey (i) : keys i .glob
  rev {i k} : keys i k → keys i k.rev
  accurate (s : Sonde C.R W.b W.B) :
    s.sense.Accurate (keys s.i) (s.cuts W.dial cuts) (labels s.i)

abbrev Insignia (x y : W.α → Wrd W.I) :=
  ∀ i, (p : Nat.Primes) → (W.I → GQ) →
    Matrix (y i).ι (x i).ι ℤ_[p]

variable {W} {N : W.α → ℝ} {ps : List (Cut W.T)}
variable {x y z : W.α → Wrd W.I} {d e : W.T}

abbrev rune (op : ∀ i, WOp (x i) (y i)) : W.Insignia x y :=
  fun i => (op i).mat

namespace Stele

variable (S : W.Stele N ps)

abbrev Test (s : Sonde C.R W.b W.B) (x y : W.α → Wrd W.I) :=
  s.sense.TestMat (x s.i) (y s.i)

/-- Matrix certificate for an auxiliary arrow, at one sonde. -/
def Relief (s : Sonde C.R W.b W.B) (f : W.Mould S.cuts x y d)
    (M : W.Insignia x y) : Prop :=
  ∃ m : Test s x y, W.station.Shows s (S.keys s.i) f m ∧
    ∀ l, S.labels s.i l →
      m l = (M s.i s.p l).map (PadicInt.toZModPow s.n)

/-- Matrix certificate for a hard-precision arrow. -/
structure Inscription (f : W.Tablet N ps x y d) (M : W.Insignia x y) : Prop where
  src : W.Valid x
  tgt : W.Valid y
  lift : ∃ g, S.chisel.engrave src tgt g = f ∧ ∀ s, S.Relief s g M

/-- A gate can be read on the stele. -/
structure Access (k : Gate W.b W.I) : Prop where
  restr : W.station.Restr (k.cuts W.dial) S.cuts
  key (i) : S.keys i (k.key i)

/-- Zero-fee version. -/
def Inscribed (f : W.stone N ps x ⟶ W.stone N ps y) (M : W.Insignia x y) :=
  S.Inscription (.ofNat f) M

variable {S} {M M' : W.Insignia x y} {R : W.Insignia y z}

namespace Inscription
variable {f f' : W.Tablet N ps x y d}

lemma eq (hf : S.Inscription f M) (hf' : S.Inscription f' M')
    (e : ∀ i p l, S.labels i l → M i p l = M' i p l) : f = f' := by
  rcases hf with ⟨hx, hy, g, rfl, hg⟩
  rcases hf' with ⟨_, _, g', rfl, hg'⟩
  apply congrArg
  refine Station.ext_shows (S.slot hx) (S.slot hy) fun s => ?_
  obtain ⟨_, h, r⟩ := hg s
  obtain ⟨_, h', r'⟩ := hg' s
  exact h.compared h' (S.accurate s)
    fun l hl => by rw [r l hl, r' l hl, e _ _ _ hl]

lemma replace (hf : S.Inscription f M)
    (e : ∀ i p l, S.labels i l → M i p l = M' i p l) :
    S.Inscription f M' := by
  rcases hf with ⟨hx, hy, g, rfl, hg⟩
  refine ⟨hx, hy, g, rfl, fun s => ?_⟩
  obtain ⟨_, h, r⟩ := hg s
  exact ⟨_, h, fun l hl => by rw [r l hl, e _ _ _ hl]⟩

lemma relax (hf : S.Inscription f M) (le : d ≤ e) :
    S.Inscription (f.relax le) M := by
  rcases hf with ⟨hx, hy, g, rfl, hg⟩
  refine ⟨hx, hy, _, S.chisel.engrave_relax .., fun s => ?_⟩
  obtain ⟨_, h, r⟩ := hg s
  exact ⟨_, h.relax le, r⟩

lemma id (hx : W.Valid x) :
    S.Inscription (.id (W.stone N ps x)) 1 := by
  refine ⟨hx, hx, _, S.chisel.engrave_id .., fun s => ?_⟩
  exact ⟨1, .id (S.slot hx), fun _ _ => by simp⟩

lemma comp {g : W.Tablet N ps y z e}
    (hf : S.Inscription f M) (hg : S.Inscription g R) :
    S.Inscription (f.comp g) (fun i p l => R i p l * M i p l) := by
  rcases hf with ⟨hx, hy, a, rfl, ha⟩
  rcases hg with ⟨_, hz, b, rfl, hb⟩
  refine ⟨hx, hz, _, S.chisel.engrave_comp hx hy a hz b, fun s => ?_⟩
  obtain ⟨_, h, r⟩ := ha s
  obtain ⟨_, h', r'⟩ := hb s
  exact ⟨_, h.comp h', fun l hl => by rw [r l hl, r' l hl]; exact Matrix.map_mul.symm⟩

lemma zero (hx : W.Valid x) (hy : W.Valid y) :
    S.Inscription (0 : W.Tablet N ps x y d) 0 :=
  ⟨hx, hy, _, S.chisel.engrave_zero .., fun _ =>
    ⟨_, .zero (S.slot hx) (S.slot hy), fun _ _ => by simp⟩⟩

lemma add (hf : S.Inscription f M) (hf' : S.Inscription f' M') :
    S.Inscription (f + f') (M + M') := by
  rcases hf with ⟨hx, hy, a, rfl, ha⟩
  rcases hf' with ⟨_, _, b, rfl, hb⟩
  refine ⟨hx, hy, _, S.chisel.engrave_add .., fun s => ?_⟩
  obtain ⟨_, h, r⟩ := ha s
  obtain ⟨_, h', r'⟩ := hb s
  exact ⟨_, h.add h', fun l hl => by ext; simp [r l hl, r' l hl]⟩

lemma zsmul (hf : S.Inscription f M) (n : ℤ) :
    S.Inscription (n • f) (n • M) := by
  rcases hf with ⟨hx, hy, a, rfl, ha⟩
  let e : W.Mould S.cuts x y d →+ W.Tablet N ps x y d :=
    AddMonoidHom.mk' _ (S.chisel.engrave_add hx hy)
  refine ⟨hx, hy, _, map_zsmul e n a, fun s => ?_⟩
  obtain ⟨_, h, r⟩ := ha s
  refine ⟨_, h.zsmul n, fun l hl => ?_⟩
  ext
  simp [r l hl]

lemma sum {ι : Type*} [Fintype ι] (hx : W.Valid x) (hy : W.Valid y)
    {f : ι → W.Tablet N ps x y d} {m : ι → W.Insignia x y}
    (hf : ∀ i, S.Inscription (f i) (m i)) :
    S.Inscription (∑ i, f i) (∑ i, m i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (d := d) (S := S) hx hy)
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i).add ih

end Inscription

lemma Inscription.nat {f : W.Tablet N ps x y 0} (hf : S.Inscription f M) :
    S.Inscribed f.nat M := by
  rwa [Inscribed, Sat.ofNat_nat]

namespace Inscribed

variable {f f' : W.stone N ps x ⟶ W.stone N ps y}

lemma sat (hf : S.Inscribed f M) : S.Inscription (.ofNat f) M := hf
lemma src (hf : S.Inscribed f M) : W.Valid x := hf.sat.src
lemma tgt (hf : S.Inscribed f M) : W.Valid y := hf.sat.tgt

lemma eq (hf : S.Inscribed f M) (hf' : S.Inscribed f' M')
    (e : ∀ i p l, S.labels i l → M i p l = M' i p l) : f = f' := by
  rw [← Sat.nat_ofNat f, hf.sat.eq hf'.sat e, Sat.nat_ofNat]

lemma replace (hf : S.Inscribed f M)
    (e : ∀ i p l, S.labels i l → M i p l = M' i p l) :
    S.Inscribed f M' :=
  hf.sat.replace e

lemma id (hx : W.Valid x) :
    S.Inscribed (𝟙 (W.stone N ps x)) 1 := by
  rw [Inscribed, Sat.ofNat_id]
  exact .id hx

lemma comp {g : W.stone N ps y ⟶ W.stone N ps z}
    (hf : S.Inscribed f M) (hg : S.Inscribed g R) :
    S.Inscribed (f ≫ g) (fun i p l => R i p l * M i p l) := by
  rw [Inscribed, Sat.ofNat_comp]
  exact (hf.sat.comp hg.sat).relax _

abbrev ofNatAddHom {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Preadditive D] (F G : T ⥤ D) :
    (F ⟶ G) →+ Sat F G 0 :=
  AddMonoidHom.mk' Sat.ofNat fun a b => by
    ext
    simp

lemma zero (hx : W.Valid x) (hy : W.Valid y) :
    S.Inscribed (0 : W.stone N ps x ⟶ W.stone N ps y) 0 := by
  change S.Inscription (ofNatAddHom _ _ 0) _
  rw [map_zero]
  exact .zero hx hy

lemma add (hf : S.Inscribed f M) (hf' : S.Inscribed f' M') :
    S.Inscribed (f + f') (M + M') := by
  change S.Inscription (ofNatAddHom _ _ (f + f')) _
  rw [map_add]
  exact hf.sat.add hf'.sat

lemma zsmul (hf : S.Inscribed f M) (n : ℤ) :
    S.Inscribed (n • f) (n • M) := by
  change S.Inscription (ofNatAddHom _ _ (n • f)) _
  rw [map_zsmul]
  exact hf.sat.zsmul n

lemma sum {ι : Type*} [Fintype ι] (hx : W.Valid x) (hy : W.Valid y)
    {f : ι → (W.stone N ps x ⟶ W.stone N ps y)} {m : ι → W.Insignia x y}
    (hf : ∀ i, S.Inscribed (f i) (m i)) :
    S.Inscribed (∑ i, f i) (∑ i, m i) := by
  change S.Inscription (ofNatAddHom _ _ (∑ i, f i)) _
  rw [map_sum]
  exact .sum hx hy (fun i => (hf i).sat)

end Inscribed

variable {op : ∀ i, WOp (x i) (y i)}

lemma certify (hf : W.station.Has S.cuts d op)
    (hk : ∀ i l, l ∈ (op i).keys → S.keys i l) :
    S.Inscription
      (S.chisel.engrave hf.src.valid hf.tgt.valid (W.station.eval S.cuts d op))
      (rune op) :=
  ⟨hf.src.valid, hf.tgt.valid, _, rfl, fun s =>
    ⟨_, hf.shows s (hk _), fun _ _ => rfl⟩⟩

lemma bite {qs} (r : W.station.Restr qs S.cuts) :
    W.Chisel N qs S.cuts :=
  WX.chisel N (fun _ hw => Chisel.wedge ((S.slot hw).restr r))

lemma chisel_of {qs} (r : W.station.Restr qs S.cuts) : W.Chisel N qs ps :=
  (bite r).trans S.chisel

lemma certify_restr {qs} (hf : W.station.Has qs d op)
    (hk : ∀ i l, l ∈ (op i).keys → S.keys i l)
    (r : W.station.Restr qs S.cuts) :
    S.Inscription
      ((chisel_of r).engrave hf.src.valid hf.tgt.valid (W.station.eval qs d op))
      (rune op) := by
  have a := S.slot hf.src.valid
  have b := S.slot hf.tgt.valid
  rw [← (bite r).engrave_descend _ _ _ S.chisel (a.restr r) (b.restr r),
      hf.eval_descend a b r]
  exact certify (hf.res a b r) hk

lemma certify_global (S : W.Stele N ps) (hf : W.station.Works .glob d op) :
    S.Inscription (paidSat N (W.runG (.rat _) ps d op)) (rune op) := by
  have a := S.slot hf.src
  have b := S.slot hf.tgt
  have h : W.station.Has [] d op := hf.has
  rw [← S.chisel.engrave_global hf.src hf.tgt h a b]
  refine certify (h.qslot a b) ?_
  intro i l hl
  rcases hf.single i l hl with rfl | rfl | rfl <;> exact S.globalKey i

end Stele

variable {k : Gate W.b W.I} {op : ∀ i, WOp (x i) (y i)}

namespace Chisel

/-- Evaluate and pass to hard precision. -/
def hit (h : W.Chisel N (k.cuts W.dial) ps) (hf : W.station.Works k d op) :
    W.Tablet N ps x y d :=
  h.engrave hf.src hf.tgt (W.station.eval _ d op)

variable (h : W.Chisel N (k.cuts W.dial) ps)

lemma hit_def (hf : W.station.Works k d op) :
    h.hit hf =
      h.carve hf.src hf.tgt (paidSat N (W.evalG (.rat _) (k.cuts W.dial) d op)) :=
  h.engrave_eval hf.src hf.tgt op

lemma hit_rat (hf : W.station.Works k d op)
    (rx : QSlot.Restr (W.XQ x) (k.cuts W.dial) ps)
    (ry : QSlot.Restr (W.XQ y) (k.cuts W.dial) ps) :
    h.hit hf =
      paidSat N ((W.evalG (.rat _) (k.cuts W.dial) d op).descend rx ry) := by
  rw [hit_def, carve_rat h _ _ rx ry]

lemma carve_hit (hf : W.station.Works k d op) {qs} (i : W.Chisel N ps qs) :
    i.carve hf.src hf.tgt (h.hit hf) = (h.trans i).hit hf :=
  carve_engrave ..

lemma edge_hit_nat (hf : W.station.Works k 0 op) :
    h.edge hf.src ≫ (h.hit hf).nat =
      (W.shPrec N).map (W.evalG0 (.rat _) (k.cuts W.dial) op) ≫ h.edge hf.tgt := by
  rw [hit_def, evalG0, ← paid_nat]
  apply NatTrans.ext
  exact funext (fun _ => h.edge_carve hf.src hf.tgt _ _ _ _)

end Chisel

namespace Stele.Access

variable {S : W.Stele N ps} (a : S.Access k)
include a

lemma chisel : W.Chisel N (k.cuts W.dial) ps := chisel_of a.restr

lemma certify (hf : W.station.Works k d op) :
    S.Inscription (a.chisel.hit hf) (rune op) := by
  refine certify_restr hf.has ?_ a.restr
  intro i l hl
  rcases hf.single i l hl with rfl | rfl | rfl
  · exact S.globalKey i
  · exact a.key i
  · exact S.rev (a.key i)

lemma certify_rat (hf : W.station.Works k d op)
    (rx : QSlot.Restr (W.XQ x) (k.cuts W.dial) ps)
    (ry : QSlot.Restr (W.XQ y) (k.cuts W.dial) ps) :
    S.Inscription
      (paidSat N ((W.evalG (.rat _) (k.cuts W.dial) d op).descend rx ry))
      (rune op) := by
  rw [← a.chisel.hit_rat hf]
  exact a.certify hf

end Stele.Access

/-! ## One archimedean pin -/

lemma listen_of_restrict (r : W.station.Restr (k.cuts W.dial) ps)
    (s : Sonde C.R W.b W.B) :
    s.sense.Listens (s.cuts W.dial ps) (k.key s.i) := by
  apply Sense.Restr.listens
  rw [← Sonde.cuts_gate s k W.dial]
  exact r s

open LegTwist

variable (W)

abbrev SunSpan := Cut (Ctrl W.b.u ℝ)

abbrev archPole (t : W.SunSpan) := (atlas W.P).cut false t

lemma archPole_val (t : W.SunSpan) (i) :
    (W.archPole t).val i = (t.val i) • Pole.H := rfl

abbrev sunCut (r : W.I) (t : W.SunSpan) : Cut W.T :=
  pinCut r (W.archPole t)

lemma sunCuts (r : W.I) (t : W.SunSpan) :
    (Gate.arch r t).cuts W.dial = [W.sunCut r t] := rfl

lemma sunCut_mono (r : W.I) : Monotone (W.sunCut r) := by
  intro t u le
  change (unary r (W.archPole t).val : W.T) ≤ unary r (W.archPole u).val
  apply (unary r).monotone'
  intro i
  rw [archPole_val, archPole_val]
  exact smul_le_smul_of_nonneg_right (le i) Pole.H_nonneg

/-- A pin long enough to vanish on `ps` in hard precision. -/
structure Gnomon (N : W.α → ℝ) (ps : List (Cut W.T)) (r : W.I) where
  t : W.SunSpan
  chisel : W.Chisel N ((Gate.arch r t).cuts W.dial) ps

variable {W} {r : W.I}

lemma sunRestr (r : W.I) {t u : W.SunSpan} (le : t ≤ u) :
    W.station.Restr ((Gate.arch r u).cuts W.dial) ((Gate.arch r t).cuts W.dial) := by
  apply W.station.restr_of_le
  rw [sunCuts, sunCuts]
  simpa only [List.mem_singleton, exists_eq_left, forall_eq] using W.sunCut_mono r le

lemma gate_slot (w : k.WF) (hx : W.Valid x) :
    W.station.Slot (k.cuts W.dial) x :=
  W.station.gate w hx

lemma archAccurate (t : W.SunSpan)
    (s : Sonde C.R W.b W.B) :
    s.sense.Accurate (WKey.InArch {r})
      (s.cuts W.dial ((Gate.arch r t).cuts W.dial)) (fun _ => True) := by
  apply s.sense.accurate_arch
  intro z hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact listen_of_restrict (k := Gate.arch z t) W.station.restr_self s

namespace Gnomon

variable (g : W.Gnomon N ps r)

abbrev gate : Gate W.b W.I := .arch r g.t

def stele : W.Stele N ps where
  cuts := g.gate.cuts W.dial
  chisel := g.chisel
  slot := fun _ => gate_slot (Gate.wf_arch ..)
  keys _ := WKey.InArch {r}
  labels _ _ := True
  globalKey _ := WKey.inArch_glob
  rev := WKey.InArch.rev
  accurate := archAccurate g.t

lemma access_of_le {t : W.SunSpan} (le : g.t ≤ t) :
    g.stele.Access (.arch r t) :=
  ⟨sunRestr r le, fun _ => Or.inr ⟨r, Set.mem_singleton r, _, rfl⟩⟩

lemma access : g.stele.Access g.gate :=
  g.access_of_le le_rfl

def more {t : W.SunSpan} (le : g.t ≤ t) : W.Gnomon N ps r :=
  ⟨t, (g.access_of_le le).chisel⟩

def refine {qs} (h : W.Chisel N ps qs) : W.Gnomon N qs r :=
  ⟨g.t, g.chisel.trans h⟩

/-- `g` and `h` need not directly compare; use a larger pin. -/
lemma common (h : W.Gnomon N ps r) :
    ∃ k : W.Gnomon N ps r, g.t ≤ k.t ∧ h.t ≤ k.t :=
  ⟨g.more (le_self_add (a := g.t) (b := h.t)), le_self_add, le_add_self⟩

end Gnomon

/-! ## A compatible operation at every length -/

/-- Arch operations for all durations, with proposed length-independent
matrix. Fee zero. Laws in `Good`. -/
structure SunInk (W : WX C) (r : W.I) (x y : W.α → Wrd W.I) where
  op : W.SunSpan → ∀ i, WOp (x i) (y i)
  mat : W.Insignia x y

namespace SunInk

variable (a : W.SunInk r x y)

structure Good : Prop where
  works (t) : W.station.Works (.arch r t) 0 (a.op t)
  matrix (t) : rune (a.op t) = a.mat

open Classical in
/-- Choice-independent under the laws and given some sufficiently long pin.
Otherwise zero. -/
def arrow (N ps) : W.stone N ps x ⟶ W.stone N ps y :=
  if h : a.Good ∧ Nonempty (W.Gnomon N ps r) then
    let g := h.2.some
    (g.chisel.hit (h.1.works g.t)).nat
  else 0

variable {a}

namespace Good

variable (h : a.Good)
include h

lemma src : W.Valid x := (h.works 0).src
lemma tgt : W.Valid y := (h.works 0).tgt

lemma hit_cert {S : W.Stele N ps} {t : W.SunSpan}
    (b : S.Access (.arch r t)) :
    S.Inscribed (b.chisel.hit (h.works t)).nat a.mat := by
  rw [← h.matrix t]
  exact (b.certify (h.works t)).nat

lemma hit_eq (g k : W.Gnomon N ps r) :
    (g.chisel.hit (h.works g.t)).nat = (k.chisel.hit (h.works k.t)).nat := by
  obtain ⟨j, le, le'⟩ := g.common k
  exact ((h.hit_cert g.access).eq (h.hit_cert (g.access_of_le le))
    (fun _ _ _ _ => rfl)).trans
    ((h.hit_cert (k.access_of_le le')).eq (h.hit_cert k.access)
      (fun _ _ _ _ => rfl))

lemma value (g : W.Gnomon N ps r) :
    a.arrow N ps = (g.chisel.hit (h.works g.t)).nat := by
  rw [arrow, dite_eq_left ⟨h, ⟨g⟩⟩]
  exact h.hit_eq ..

lemma certify {S : W.Stele N ps} {t : W.SunSpan}
    (b : S.Access (.arch r t)) :
    S.Inscribed (a.arrow N ps) a.mat := by
  rw [h.value ⟨t, b.chisel⟩]
  exact h.hit_cert b

lemma inscribed (g : W.Gnomon N ps r) :
    g.stele.Inscribed (a.arrow N ps) a.mat :=
  h.certify g.access

lemma edge_from (g : W.Gnomon N ps r) :
    g.chisel.edge h.src ≫ a.arrow N ps =
      (W.shPrec N).map (W.evalG0 (.rat _) (g.gate.cuts W.dial) (a.op g.t)) ≫
        g.chisel.edge h.tgt := by
  rw [h.value g]
  exact g.chisel.edge_hit_nat (h.works g.t)

lemma edge (g : W.Gnomon N ps r) {qs} (j : W.Chisel N ps qs) :
    j.edge h.src ≫ a.arrow N qs = a.arrow N ps ≫ j.edge h.tgt := by
  have e : a.arrow N qs = (j.carve h.src h.tgt (g.chisel.hit (h.works g.t))).nat := by
    rw [Chisel.carve_hit]
    exact h.value (g.refine j)
  rw [e, h.value g]
  apply NatTrans.ext
  exact funext (fun _ => j.edge_carve _ _ _ _ _ _)

end Good
end SunInk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
