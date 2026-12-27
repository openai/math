module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Lifting and finite reindexings

`Station.Reindex` expresses coherence of two stations under a
reindexing. Lifts transfer across it on regular slots, and glue from
finite reindexing covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}

variable {β : Type} {c : Budget β} {r : β → α}
variable {U : Type} [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
variable {E : Dial c I U} {τ : TMap T U}

attribute [local instance] Vec.pushId

open Filter


namespace Station

structure Reindex (S : Station R B D) (r : β → α) (le : (b.comp r).LinLe c)
    (H : Station R (fun i => B (r i)) E) (τ : TMap T U) : Prop where
  eval (i d) : E.eval i (τ d) = D.eval (r i) d
  rays : τ.Rays D.rays E.rays
  valid {x} : S.Valid x → H.Valid (x ∘ r)
  fits {x} (hx : S.Valid x) :
    ∃ X : Txn (Obj.change (House.pull B r le.le)) τ (S.X x) (H.X (x ∘ r)),
      ∀ t v, ((H.scan (valid hx)).test t).pt (X.pt v) = ((S.scan hx).test (t.over b B r)).pt v

end Station


namespace Scan

/- Same argument as GrowPort, for reindexing and arbitrary sonde comparison. -/

variable {X : Room R B D} {Y : Room R (fun i => B (r i)) E}
variable {M : ∀ s : Sonde R b B, s.Room} {N : ∀ t : Sonde R c (fun i => B (r i)), t.Room}
variable {S : Scan D X M} {H : Scan E Y N}
variable {le : (b.comp r).Le c}
variable {F : Txn (Obj.change (House.pull B r le)) τ X Y}
variable (g : ∀ t, Txn (𝟭 _) (.id _) (M (t.over b B r)) (N t))
variable (deg : ∀ t : Sonde R c (fun i => B (r i)), ∀ d, (t.over b B r).tw D d = t.tw E (τ d))

private def pulled (d : T) :
    (Seen.pull c r).obj (shelf D M d) ≅ shelf E N (τ d) :=
  Pi.isoMk fun t => (g t).land _ _ (deg t d)

private lemma pulled_naturality {d e} (h : d ≤ e) :
    (Seen.pull c r).map (up D M h) ≫ (pulled g deg e).hom =
      (pulled g deg d).hom ≫ up E N (τ.monotone h) :=
  funext fun t => (g t).naturality_land (deg t d) (deg t e)
    (((t.over b B r).tw D).monotone h) ((t.tw E).monotone (τ.monotone h))

private lemma ap_pull_up {d e} (h : d ≤ e) :
    ((S.rig d).pull r le).ap ((S.rig e).pull r le)
      ((Obj.change (House.pull B r le)).map ((Γ X).map (homOfLE h))) =
    (Seen.pull c r).map (up D M h) :=
  (Rig.ap_pull ..).trans (congrArg _ (S.ap_up h))


private def Compat (S : Scan D X M) (H : Scan E Y N)
    (F : Txn (Obj.change (House.pull B r le)) τ X Y)
    (g : ∀ t, Txn (𝟭 _) (.id _) (M (t.over b B r)) (N t)) : Prop :=
  ∀ t : Sonde R c (fun i => B (r i)),
    S.Push H F (t.over b B r) t (L' := 𝟭 (Obj t.sense.P)) (τ' := .id (STw t.p I)) (g t)



private lemma pulled_conc (h : Compat S H F g) {d} (hc : Concentrated X d) :
    ((S.rig d).pull r le).ap (H.rig (τ d)) (F.app d).hom = (pulled g deg d).hom := by
  apply Rig.ap_eq_of_flash _ _
    ((S.repr hc).spanned.push (Obj.change (House.pull B r le))) (H.repr (F.conc hc))
  rintro t _ ⟨v,-,rfl⟩
  erw [Rig.flash_pull]
  have e := (h t).pt ⟨d,v⟩
  rw [F.pt_land rfl, H.pt_mk, S.pt_mk, (g t).pt_land (x := (t.over b B r).tw D d) (deg t d), Vec.push_id] at e
  exact Pt.mk_eq_mk.mp e.symm

private lemma pulled_compatible (h : Compat S H F g) (rays : τ.Rays D.rays E.rays) (d) :
    ((S.rig d).pull r le).ap (H.rig (τ d)) (F.app d).hom = (pulled g deg d).hom := by
  apply H.shelf_ext rays
  filter_upwards [S.pm.conc_high] with e he
  intro i
  exact (Rig.ap_square (ap_pull_up i) (pulled_conc g deg h he)
    rfl (H.ap_up _) (F.naturality i)).symm.trans (pulled_naturality g deg i)

end Scan


namespace Sense

variable {q : Nat.Primes} (M : Sense R q I) {a b : List (Cut (STw q I))}

private def castSlot (e : a = b) (x : Wrd I) :
    Txn (𝟭 _) (.id _) (M.slot x a) (M.slot x b) :=
  e ▸ (Txn.id (M.slot x a))

private lemma castSlot_π (e : a = b) (x : Wrd I) :
    (Txn.id _).NatRel (castSlot M e x) (QSlot.π (M.X x) _) (QSlot.π (M.X x) _) := by
  subst b
  intro d
  simp [castSlot]

private lemma castSlot_eval (e : a = b) {x y} (f : WOp x y) :
    (castSlot M e x).Rel (castSlot M e y) (f.eval M a) (f.eval M b) := by
  subst b
  exact Txn.rel_id _

end Sense


namespace Station

variable {S : Station R B D} {le : (b.comp r).LinLe c}
variable {H : Station R (fun i => B (r i)) E}
variable {ps : List (Cut T)} {d : T}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
variable {k : Gate b I}



namespace Reindex

variable (p : S.Reindex r le H τ)

include p

lemma zero : τ 0 = 0 := E.ext_eval (fun i => by simp [p.eval])

lemma lin (d) : τ.lin d = τ d := by simpa [p.zero] using (τ.add 0 d).symm

lemma add (a d) : τ (a + d) = τ a + τ d := by rw [τ.add, p.lin]

lemma degree (t : Sonde R c (fun i => B (r i))) (d : T) :
    (t.over b B r).tw D d = t.tw E (τ d) := by
  change _ = STw.ofTT t.p (E.eval t.i (τ d))
  rw [p.eval]
  rfl


lemma cuts (t : Sonde R c (fun i => B (r i))) (ps) :
    (t.over b B r).cuts D ps = t.cuts E (ps.map τ.cut) := by
  simp only [Sonde.cuts, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Subtype.ext
  change (t.over b B r).tw D a = t.tw E (τ.lin a)
  rw [p.lin]
  exact p.degree ..

lemma plain (d) : τ (D.plain d) = E.plain (Twist.reindexHom r le.lin d) :=
  E.ext_eval (fun i => by simp [p.eval])

lemma gate (k : Gate b I) :
    (k.reindex r le.lin).cuts E = (k.cuts D).map τ.cut := by
  simp only [Gate.cuts, Gate.cut_reindex, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Subtype.ext
  change E.plain (Twist.reindexHom r le.lin a.val) = τ.lin (D.plain a.val)
  rw [p.lin, p.plain]

private def cmp (ps) (x : α → Wrd I) (t : Sonde R c (fun i => B (r i))) :=
  Sense.castSlot (t.over b B r).sense (p.cuts t ps) (x (r t.i))

private lemma compat (hx : S.Slot ps x) (hx' : H.Slot (ps.map τ.cut) (x ∘ r)) :
    ∃ F : Txn (Obj.change (House.pull B r le.le)) τ _ _,
      Scan.Compat hx.scan hx'.scan F (p.cmp ps x) := by
  obtain ⟨F,hF⟩ := p.fits hx.valid
  have c : Scan.Compat (S.scan hx.valid) (H.scan hx'.valid) F (fun _ => .id _) :=
    fun t => ⟨p.rays, .id _, fun v => (hF t v).trans (Txn.pt_id _).symm⟩
  have d : F.Descends ps (ps.map τ.cut) :=
    F.descends p.rays (S.scan hx.valid).pm.toIsWeak (H.scan hx'.valid).pm.toIsWeak
      (S.scan hx.valid).pm.conc_high hx.reg hx'.reg (fun _ => Iff.rfl)
  exact ⟨_, fun t => (c t).qslot_of hx.reg hx.regSense hx'.reg hx'.regSense
    (F.natRel_π d) (Sense.castSlot_π _ (p.cuts t ps) _)⟩


private lemma lIso (hx : S.Slot ps x) (hx' : H.Slot (ps.map τ.cut) (x ∘ r)) (a) :
    ((hx.rig a).pull r le.le).LIso (hx'.rig (τ a)) (Scan.pulled (p.cmp ps x) p.degree a) := by
  obtain ⟨F,c⟩ := p.compat hx hx'
  exact .of_iso (F.app a) (Scan.pulled_compatible _ _ c p.rays a)

private lemma square (q : S.Pledge ps d f)
    (q' : H.Pledge (ps.map τ.cut) (τ d) (fun i => f (r i)))
    (a b) (h : a + d ≤ b) (h' : τ a + τ d ≤ τ b) :
    (Seen.pull c r).map (q.arrow.app a b h) ≫ (Scan.pulled (p.cmp ps y) p.degree b).hom =
      (Scan.pulled (p.cmp ps x) p.degree a).hom ≫ q'.arrow.app (τ a) (τ b) h' :=
  funext fun t => (Sense.castSlot_eval _ (p.cuts t ps) (f (r t.i))).land
    (p.degree t a) (p.degree t b) (q.arrow.fee (t.over _ B r) h) (q'.arrow.fee t h')


/-- Comparing lifts at specified twists. -/
lemma lifts_iff (q : S.Pledge ps d f)
    (q' : H.Pledge (ps.map τ.cut) (τ d) (fun i => f (r i)))
    (a b) (h : a + d ≤ b) (h' : τ a + τ d ≤ τ b) :
    ((q.src.rig a).pull r le.le).Lift ((q.tgt.rig b).pull r le.le)
      ((Seen.pull c r).map (q.arrow.app a b h)) ↔
    q'.Lifts (τ a) (τ b) h' := by
  have x := p.lIso q.src q'.src a
  have y := p.lIso q.tgt q'.tgt b
  have e := p.square q q' a b h h'
  exact ⟨fun l => x.lse.lift_of_comp ((l.comp y.hom).congr e),
    fun l => y.lsm.lift_of_comp ((x.hom.comp l).congr e.symm)⟩

lemma pledge (hx : H.Slot (ps.map τ.cut) (x ∘ r)) (hy : H.Slot (ps.map τ.cut) (y ∘ r))
    (q : S.Pledge ps d f) :
    H.Pledge (ps.map τ.cut) (τ d) (fun i => f (r i)) :=
  ⟨hx, hy, fun i => by rw [p.eval]; exact q.cost _, fun t => by
    rw [← p.cuts]; exact q.admits (t.over ..)⟩

lemma has (hτ : Function.Surjective τ)
    (hx : H.Slot (ps.map τ.cut) (x ∘ r)) (hy : H.Slot (ps.map τ.cut) (y ∘ r))
    (hf : S.Has ps d f) :
    H.Has (ps.map τ.cut) (τ d) (fun i => f (r i)) := by
  have q := p.pledge hx hy hf.pledge
  apply q.high
  apply Eventually.of_forall
  rintro a
  obtain ⟨a,rfl⟩ := hτ a
  exact q.post (p.add a d).le (p.add a d).ge
    ((p.lifts_iff hf.pledge q a _ le_rfl _).mp ((hf.lift_app ..).pull _ _))

lemma has_gate [H.Standard] (hτ : Function.Surjective τ) (hk : k.WF)
    (hf : S.Has (k.cuts D) d f) :
    H.Has ((k.reindex r le.lin).cuts E) (τ d) (fun i => f (r i)) := by
  rw [p.gate]
  refine p.has hτ ?_ ?_ hf <;> rw [← p.gate]
  · exact H.gate (hk.reindex ..) (p.valid hf.src.valid)
  · exact H.gate (hk.reindex ..) (p.valid hf.tgt.valid)


lemma works [H.Standard] (hτ : Function.Surjective τ)
    (hext : ∀ w, H.Valid w → ∃ u, S.Valid u ∧ u ∘ r = w)
    (hf : S.Works k d f) :
    H.Works (k.reindex r le.lin) (τ d) (fun i => f (r i)) where
  wf := hf.wf.reindex ..
  single i := by rw [Gate.key_reindex]; exact hf.single _
  avail i := hf.avail _
  has := p.has_gate hτ hf.wf hf.has
  has_right hw := by
    obtain ⟨u,hu,rfl⟩ := hext _ hw
    exact p.has_gate hτ hf.wf (hf.has_right hu)

end Reindex


/-!
## Assembling finite covers

For convenience we encapsulate the local test conditions in
`PullHas` and `PullWorks`, so cover lemmas needn't quantify
dependent families of dials.
-/

/-- Local lift conditions on a pullback (with unchanged budget). -/
structure PullHas (S : Station R B D) (ps : List (Cut T)) (d : T)
    {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) (r : β → α) : Prop where
  cost (i : β) : (f (r i)).cost ≤ D.eval (r i) d
  admits (t : Sonde R (b.comp r) (fun i => B (r i))) :
    (f (r t.i)).Admits t.sense ((t.over b B r).cuts D ps)
  lifts (q : S.Pledge ps d f) (a b') (h : a + d ≤ b') :
    ((q.src.rig a).reindex r).Lift ((q.tgt.rig b').reindex r)
      ((Seen.reindex r).map (q.arrow.app a b' h))

structure PullWorks (S : Station R B D) (k : Gate b I) (d : T)
    {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) (r : β → α) : Prop where
  single (i : β) : (f (r i)).Single (k.key (r i))
  avail (i : β) : (f (r i)).Avail
  has : S.PullHas (k.cuts D) d f r
  has_right {w} : S.Valid w → S.PullHas (k.cuts D) d (fun i => (f i).right (w i)) r


section
variable {G : Dial (b.comp r) I U} {N : Station R (fun i => B (r i)) G}
variable {l : (b.comp r).LinLe (b.comp r)}
variable (p : S.Reindex r l N τ)
include p

lemma Reindex.pullHas (hf : N.Has (ps.map τ.cut) (τ d) (fun i => f (r i))) :
    S.PullHas ps d f r where
  cost i := by rw [← p.eval]; exact hf.cost _
  admits t := by rw [p.cuts]; exact hf.admits t
  lifts q a b h :=
    (p.lifts_iff q hf.pledge a b h (by rw [← p.add]; exact τ.monotone h)).mpr (hf.lift_app ..)

lemma Reindex.pullHas_gate (hf : N.Has ((k.reindex r l.lin).cuts G) (τ d) (fun i => f (r i))) :
    S.PullHas (k.cuts D) d f r :=
  p.pullHas (by rw [← p.gate]; exact hf)

lemma Reindex.pullWorks (hf : N.Works (k.reindex r l.lin) (τ d) (fun i => f (r i))) :
    S.PullWorks k d f r where
  single i := by simpa using hf.single i
  avail i := hf.avail i
  has := p.pullHas_gate hf.has
  has_right hw := p.pullHas_gate (hf.has_right (p.valid hw))

end


variable {κ : Type*} [Finite κ] (A : κ → Set α) (hc : ∀ i, ∃ j, i ∈ A j)
include hc


lemma has_cover (hx : S.Slot ps x) (hy : S.Slot ps y)
    (hf : ∀ j, S.PullHas ps d f (Subtype.val : A j → α)) :
    S.Has ps d f := by
  have q : S.Pledge ps d f := by
    refine ⟨hx,hy,fun i => ?_, fun s => ?_⟩
    · obtain ⟨j,h⟩ := hc i
      exact (hf j).cost ⟨i,h⟩
    · obtain ⟨j,h⟩ := hc s.i
      exact (hf j).admits (s.atIndex ⟨s.i,h⟩)
  apply q.high
  filter_upwards [hx.scan.pm.conc_high,
    (D.rays.high_shift d).eventually hy.scan.pm.conc_high] with a ha ha'
  exact Rig.lift_cover (hx.scan.repr ha) (hy.scan.repr ha') A hc (fun j => (hf j).lifts q ..)

lemma works_cover [S.Standard] (hk : k.WF) (hx : S.Valid x) (hy : S.Valid y)
    (hf : ∀ j, S.PullWorks k d f (Subtype.val : A j → α)) :
    S.Works k d f where
  wf := hk
  single i := by
    obtain ⟨j,h⟩ := hc i
    exact (hf j).single ⟨i,h⟩
  avail i := by
    obtain ⟨j,h⟩ := hc i
    exact (hf j).avail ⟨i,h⟩
  has := has_cover A hc (S.gate hk hx) (S.gate hk hy) (fun j => (hf j).has)
  has_right hw :=
    has_cover A hc (S.gate hk (S.valid_mul hx hw)) (S.gate hk (S.valid_mul hy hw))
      (fun j => (hf j).has_right hw)

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
