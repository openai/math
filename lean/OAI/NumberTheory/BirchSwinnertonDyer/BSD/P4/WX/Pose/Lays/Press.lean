module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinCrown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI

/-! # Test board on terminal spoke star

On `Z` with a root mark (away from the probe characteristic),
certificate that a Sat map realizes a
matrix profile. Accuracy by pinned star rule. Operations keyed by spokes
and pins on active vertices are detectable (also allowing spokes
earlier than `Z`).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Pose.Lays

open P2 P3 SharedCat LegTwist

variable {C : Context} {W : WX C}
variable {p q r : W.Pose} {X Y Z : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y) (hz : r.Lays Z)
variable (v : W.Plc) (L : W.Depth) (s : W.Probe)

abbrev sheet : List (Cut W.T) := hz.frost W.north L

abbrev inkPin : Cut Pole :=
  WKey.duration (v s.i) ⟨max (L s.i) 0, le_max_right ..⟩

def press : WBoard W.I where
  pins := [(r.root, v s.i, inkPin v L s)]
  edges := r.nodes.map fun a => (a, r.root, hz.thorn s a)

lemma press_pin :
    (r.root, v s.i, inkPin v L s) ∈ (hz.press v L s).pins := by simp [press]

lemma press_thorn {a} (ha : a ∈ r.leaves) :
    (a, r.root, hz.thorn s a) ∈ (hz.press v L s).edges :=
  List.mem_map_of_mem ha

lemma press_WFAt (away : v s.i ≠ .finite (ratPlace s.p)) : (hz.press v L s).WFAt s.p := by
  refine ⟨?_,?_,?_,.star ?_⟩
  · simp only [press, List.mem_singleton, Prod.mk.injEq]
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact ⟨away, _, le_rfl⟩
  · intro _ _ _ h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases e
    exact hz.thorn_edge s _
  · simpa [press, Function.comp_def] using r.nodup
  · intro _ _ _ h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases e
    simp [press, Function.comp_def]

lemma probe_pin (a : W.I) :
    (s.tw W.dial).cut (W.pin a v L) = STw.ordPin s.p a (inkPin v L s) := by
  apply Subtype.ext
  change STw.ofTT s.p ((W.pole _ _).eval _) = _
  simp [pole_apply, inkPin, STw.ofTT_unary, STw.coe_ordPin]

lemma press_cuts :
    (hz.press v L s).scuts s.p = s.cuts W.dial (hz.frost v L) := by
  simp only [WBoard.scuts, press, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  change _ = _ :: (r.nodes.map hz.cut).map _
  simp only [List.map_map, Function.comp_def, cut_probe, List.cons.injEq, and_true]
  exact (probe_pin v L s r.root).symm

lemma press_accurate (away : v s.i ≠ .finite (ratPlace s.p)) :
    s.sense.Accurate (hz.press v L s).Fits (s.cuts W.dial (hz.frost v L)) (hz.press v L s).Labels :=
  s.sense.accurate_board (hz.press_WFAt v L s away) (by rw [press_cuts]; simp)

/-- Colors extended off axes (arbitrary). -/
def tone (g : W.I → GQ) : ℝ → GQ :=
  Function.extend (W.k s.i) g (fun _ => 1)

@[simp] lemma tone_k (g) (a : W.I) : tone s g (W.k s.i a) = g a :=
  (W.k s.i).injective.extend_apply ..

include hz in
lemma tone_root (g) : tone s g (Z s.i).star.root = g r.root := by
  rw [← hz.root, tone_k]

lemma tone_positive {g} (h : (hz.press v L s).Labels g) :
    ∃ t, (Z s.i).star.Positive t (tone s g) := by
  have aux (b) (hb : (Z s.i).star.Leaf b) :
      ∃ t, 0 < (Z s.i).star.wind b (tone s g b * (tone s g (Z s.i).star.root)⁻¹) t := by
    rw [← Ribbon.mem_leaves, ← hz.leaves] at hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨t,ht⟩ := h.2 (hz.press_thorn v L s ha)
    refine ⟨t,?_⟩
    rw [hz.tone_root,tone_k,← div_eq_mul_inv]
    rw [thorn_spoke _ _ ha] at ht
    change 0 < ((Z _).star.spoke _).profile.toFun _ at ht
    rwa [((hz.spoke ha).valid _).apply] at ht
  classical
  choose! t ht using aux
  refine ⟨Function.update t (Z s.i).star.root 0, fun b hb => ?_⟩
  rw [Function.update_self, sub_zero, Function.update_of_ne hb.2]
  exact ht b hb

include hx in
lemma pin_prints (le : (X s.i).star ≤ (Z s.i).star) (t) :
    (hz.press v L s).Fits (.pin p.root (v s.i) t) := by
  by_cases hr : p.root = r.root
  · rw [hr]; exact .pin (hz.press_pin v L s)
  exact .leaf (hz.press_thorn v L s (hx.root_leaf s.i hz.toFits le hr)) (hz.press_pin v L s)

lemma thorn_prints (le : (X s.i).star ≤ (Z s.i).star) (ne : (Z s.i).star.mask.Nonempty)
    {a} (ha : a ∈ p.leaves) :
    (hz.press v L s).Fits (.edge a p.root (hx.thorn s a)) := by
  by_cases e : p.root = r.root
  · rw [e]
    exact .spoke (hz.press_thorn v L s (hx.leaf_of_ne hz s le ha (e ▸ p.ne_root ha)))
      (hx.thorn_same hz s le ne ha e)
  have hb := hz.press_thorn v L s (hx.root_leaf s.i hz.toFits le e)
  by_cases f : a = r.root
  · subst a
    exact .spoke_rev hb (hx.thorn_reverse hz s le ne ha rfl)
  exact .triangle (hz.press_thorn v L s (hx.leaf_of_ne hz s le ha f)) hb
    (p.ne_root ha) (hx.thorn_edge ..) (hx.thorn_triangle hz s le ne ha e f)

include hx in
lemma gate_prints (le : (X s.i).star ≤ (Y s.i).star)
    (lte : (Y s.i).star ≤ (Z s.i).star) (ne : (Z s.i).star.mask.Nonempty) :
    (hz.press v L s).Fits ((hy.gate p).key s.i) := by
  by_cases e : p.root = q.root
  · rw [hy.gate_same p e]
    exact .glob
  rw [gate,(hy.edge p).gate_move e]
  exact hy.thorn_prints hz v L s lte ne (hx.root_leaf s.i hy.toFits le e)

include hx in
lemma gate_prints_self (le : (X s.i).star ≤ (Z s.i).star) :
    (hz.press v L s).Fits ((hz.gate p).key s.i) := by
  by_cases e : p.root = r.root
  · rw [hz.gate_same p e]
    exact .glob
  rw [gate,(hz.edge p).gate_move e]
  exact .spoke (hz.press_thorn v L s (hx.root_leaf s.i hz.toFits le e)) le_rfl

include hx in
lemma go_prints (le : (X s.i).star ≤ (Z s.i).star) :
    ∀ k ∈ (p.go r X Z s.i).keys, (hz.press v L s).Fits k := by
  intro k hk
  rcases hz.go_single p s.i k hk with rfl|rfl|rfl
  · exact .glob
  · exact hx.gate_prints_self hz v L s le
  · exact (hx.gate_prints_self hz v L s le).rev

end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX.Pose.Lays
open P2 P3 SharedCat

variable {C : Context} {W : WX C}
variable {p q r u : W.Pose} {X Y Z U : Ribbon}
variable (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y))
variable (hz : r.Lays (fun _ => Z)) (hu : u.Lays (fun _ => U))
variable (L : W.Depth) {d e : W.T}

/-- Slot on the testing sheet. -/
abbrev proofSlot (_hx : p.Lays (fun _ => X)) (hz : r.Lays (fun _ => Z)) (L : W.Depth) :=
  W.limb (p.word fun _ => X) (hz.sheet L)

include hx in
lemma proof_slot :
    W.station.Slot (hz.sheet L) (p.word fun _ => X) :=
  hz.spokes_mark hx.valid_word ..

/-- Reducing a target matrix profile. -/
def inkSample (s : W.Probe) (g : W.I → GQ) :
    Ribbon.Signal X Y →+
      Matrix Y.coeff.ι X.coeff.ι (ZMod (s.p.val ^ s.n)) where
  toFun φ := ((Ribbon.normalize X Y).symm φ s.p (tone s g)).map (PadicInt.toZModPow s.n)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma inkSample_one (s : W.Probe) (g : W.I → GQ) :
    inkSample (X := X) (Y := X) s g 1 = 1 := by
  simp [inkSample]

lemma inkSample_mul (s : W.Probe) (g : W.I → GQ)
    (φ : Ribbon.Signal X Y) (ψ : Ribbon.Signal Y U) :
    inkSample (X := X) (Y := U) s g (fun ℓ t => ψ ℓ t * φ ℓ t) =
      inkSample (X := Y) (Y := U) s g ψ * inkSample (X := X) (Y := Y) s g φ := by
  simp [inkSample, Ribbon.denormalize_mul X Y U, Matrix.map_mul]

/-- Certificate: accurate proof print. -/
def Printed (a : Sat (hx.proofSlot hz L) (hy.proofSlot hz L) d) (φ : Ribbon.Signal X Y) : Prop :=
  ∀ s : W.Probe, ∃ M, W.station.Shows s (hz.press W.north L s).Fits a M ∧
    ∀ g, (hz.press W.north L s).Labels g → M g = inkSample (X := X) (Y := Y) s g φ

namespace Printed

lemma zero : Printed (d := d) hx hy hz L 0 0 := fun _ =>
  ⟨0, .zero (hx.proof_slot ..) (hy.proof_slot ..), fun _ _ => (map_zero _).symm⟩

lemma id : Printed hx hx hz L (.id _) 1 := fun _ =>
  ⟨1, .id (hx.proof_slot ..), fun _ _ => (inkSample_one ..).symm⟩

variable {hx hy hz hu L}
variable {a a' : Sat (hx.proofSlot hz L) (hy.proofSlot hz L) d} {φ φ' : Ribbon.Signal X Y}

lemma add (h : Printed hx hy hz L a φ) (k : Printed hx hy hz L a' φ') :
    Printed hx hy hz L (a + a') (φ + φ') := fun s =>
  let ⟨_,p,hp⟩ := h s
  let ⟨_,q,hq⟩ := k s
  ⟨_,p.add q, by simp +contextual [hp,hq]⟩

lemma neg (h : Printed hx hy hz L a φ) :
    Printed hx hy hz L (-a) (-φ) := fun s =>
  let ⟨_,p,hp⟩ := h s
  ⟨_,p.neg, by simp +contextual [hp]⟩

lemma comp {b : Sat (hy.proofSlot hz L) (hu.proofSlot hz L) e} {ψ : Ribbon.Signal Y U}
    (h : Printed hx hy hz L a φ) (k : Printed hy hu hz L b ψ) :
    Printed hx hu hz L (a.comp b) (fun ℓ t => ψ ℓ t * φ ℓ t) := fun s =>
  let ⟨_,p,hp⟩ := h s
  let ⟨_,q,hq⟩ := k s
  ⟨_,p.comp q, fun g l => by rw [hq g l, hp g l]; exact (inkSample_mul ..).symm⟩

lemma relax (h : Printed hx hy hz L a φ) (le : d ≤ e) :
    Printed hx hy hz L (a.relax le) φ := fun s =>
  let ⟨_,p,hp⟩ := h s
  ⟨_,p.relax le,hp⟩

lemma congr (h : Printed hx hy hz L a φ)
    (he : ∀ ℓ t g, Z.star.Positive t g → φ ℓ g = φ' ℓ g) :
    Printed hx hy hz L a φ' := by
  intro s
  obtain ⟨_,p,hp⟩ := h s
  refine ⟨_,p, fun g l => ?_⟩
  obtain ⟨_,t⟩ := hz.tone_positive W.north L s l
  rw [hp g l]
  simp [inkSample, Ribbon.denormalize_apply, he _ _ _ t]

lemma detect (h : Printed hx hy hz L a 0) : a = 0 := by
  apply Station.ext_shows (hx.proof_slot hz L) (hy.proof_slot hz L)
  intro s
  obtain ⟨_,p,hp⟩ := h s
  exact p.compared_zero (hz.press_accurate W.north L s (by simp [WX.north])) (fun g l => (hp g l).trans (map_zero _))

variable (hx hy hz L)

lemma of_has {f : ∀ i, WOp (p.word (fun _ => X) i) (q.word (fun _ => Y) i)}
    (hf : W.station.Has (hz.sheet L) d f)
    (hk : ∀ s : W.Probe, ∀ k ∈ (f s.i).keys, (hz.press W.north L s).Fits k)
    (hm : ∀ (s : W.Probe) g,
      (f s.i).mat s.p g = (Ribbon.normalize X Y).symm φ s.p (tone s g)) :
    Printed hx hy hz L (W.realize _ d f) φ :=
  fun s => ⟨_, hf.shows s (hk s),
    fun g _ => congrArg (·.map (PadicInt.toZModPow s.n)) (hm s g)⟩

lemma id_dead (hne : ¬Z.star.mask.Nonempty) :
    Sat.id (hx.proofSlot hz L) = 0 :=
  ((id hx hz L).congr fun _ _ _ h => False.elim (hne (by
    obtain ⟨_,m,_⟩ := Z.star.positive_iff.mp h
    exact ⟨_,m⟩))).detect

lemma dead (hne : ¬Z.star.mask.Nonempty) :
    Printed hx hy hz L a φ := by
  have : a = 0 := by
    have e := congrArg (fun x : Sat (hx.proofSlot hz L) (hx.proofSlot hz L) 0 =>
      (x.comp a).relax (zero_add d).le) (id_dead hx hz L hne)
    simpa [Sat.id_comp,Sat.zero_comp,Sat.relax_zero,Sat.relax_relax] using e
  rw [this]
  exact (zero hx hy hz L).congr fun _ _ _ h => False.elim (hne (by
    obtain ⟨_,m,_⟩ := Z.star.positive_iff.mp h
    exact ⟨_,m⟩))

end Printed
end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
