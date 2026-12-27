module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Fork.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskEcho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CoreImpl

/-!
# Two ports in isolation; aligning the second

Continuation, free directions and entropy of the two ports of the fork
in isolation. In the extractor, we'll use copies aligned at Z instead
of independently translated; Y records in each copy may still be
translated to the extractor's placements. We prove single-copy swing
and copy earnings; these estimates are stackable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Set Scales PState

lemma Config.Holds.base {W : Config F Λ} {f : Λ → A} {x : Base}
    (h : W.Holds x.place f) (u : Base) :
    (W.shift u).Holds (Base.place (x+u)) f :=
  h.shift u

lemma Config.Holds.back {W : Config F Λ} {f : Λ → A} {x : Base}
    (h : W.Holds x.place f) : (W.shift (-x)).Holds 0 f := by
  simpa [Base.place] using h.base (-x)

lemma DynObs.face_record_late (f : Λ → A) {u : Coeff Base} {b} (h : u.Supp (Ici b)) :
    face b (record u f) = (record 0 f : DynObs F Λ) := by
  simp [face,record,DynPose.face,h.plane.face_eq_zero,(Coeff.supp_zero _).face_eq_zero]
  simp [Coeff.plane]

lemma Coeff.Supp.clip_zero {u : Coeff Base} {b} (h : u.Supp (Ici b)) (s) :
    u.eval (clip b s) = 0 := by
  rw [← Coeff.eval_face,h.face_eq_zero,Coeff.eval_zero]

lemma drop_zero_slot (s) : drop 0 s = s := by funext; simp [drop]

lemma drop_splice (m b s t) :
    drop m (splice (m+b) s t) = splice b (drop m s) (drop m t) := by
  funext; simp [drop,splice]

lemma Coeff.Supp.delay_low {V : Type*} [Zero V] {u : Coeff V} {b}
    (h : u.Supp (Ici b)) (m) : (u.delay m).Supp (Ici (m+b)) :=
  h.delay _ (fun _ hi => Nat.add_le_add_left hi m)


namespace Stock
variable {X : Stock F A} {e : Axis} {f : A → B} {v : Base}

namespace Fork
variable (p : Fork X e f v)


/-! ## The trunk is the operation without the Y record -/

def old := X.state.shift (-p.y)

lemma old_face : p.old.face X.bound = X.state := by
  rw [old,face_shift,X.supp.face,p.low_y.neg.face_eq_zero,shift_zero]

lemma old_cut : p.old.Cut X.bound X.sym :=
  ⟨by simp [old,X.supp.front],by rw [p.old_face]; exact X.holds⟩

def sides : PState F X.Label :=
  {DynObs.record p.delta (f ∘ X.sym)} + {DynObs.record p.side X.sym}

lemma sides_later : p.sides.Later X.bound X.sym :=
  .add (.record p.low_delta (.of _ _)) (.record p.low_side (.self _))

def trunk : PState F X.Label := p.old + p.sides

lemma trunk_supp : p.trunk.Supp (Iio p.bound) := by
  rw [trunk,sides,supp_add,supp_add]
  exact ⟨(X.supp.mono (Iio_subset_Iio p.after.le)).shift p.high_y.neg,
    supp_record p.high_delta _,supp_record p.high_side _⟩

lemma trunk_quote : p.trunk.Quote X.bound X.sym X.rebate :=
  ((Quote.of_stock X le_rfl).shift p.low_y.neg).add p.sides_later

lemma trunk_eval (s a) :
    p.trunk.eval s + {Obs.record a.place X.sym} = p.M s a 0 := by
  simp only [trunk,old,sides,eval_add,eval_shift,Coeff.eval_neg,eval_singleton,
    DynObs.eval_record,M,bare,zero_smul,add_zero,← Multiset.singleton_add]
  ac_rfl

/-! ## One copy, both ports -/

@[instance_reducible]
def Y : Stock F A where
  Label := X.Label
  state := p.trunk + {DynObs.record 0 X.sym}
  sym := X.sym
  bound := p.bound
  supp := (supp_add ..).mpr ⟨p.trunk_supp, supp_record (Coeff.supp_zero _) _⟩
  holds := holds_record_zero _ _ (by simp)

lemma Y_eval (s) : p.Y.state.eval s = p.M s 0 0 := by
  simp only [Y,eval_add,eval_singleton,DynObs.eval_record,Coeff.eval_zero,trunk_eval]

@[instance_reducible]
def Z : Stock F B where
  Label := X.Label
  state := p.Y.state.shift (-p.delta)
  sym := f ∘ X.sym
  bound := p.bound
  supp := p.Y.supp.shift p.high_delta.neg
  holds s := by
    rw [eval_shift,Coeff.eval_neg,Y_eval]
    exact (p.holds_z_zero s 0).back

lemma Y_eq : p.Y.state = p.old + (p.sides + {DynObs.record 0 X.sym}) := add_assoc ..

lemma late : Later (p.sides + {DynObs.record 0 X.sym}) X.bound X.sym :=
  p.sides_later.add (.record (Coeff.supp_zero _) (.self _))

lemma potential_Y : p.Y.state.potential ≤ X.state.potential := by
  rw [p.Y_eq]
  exact (p.old_cut.le p.late (by simp only [sides, free_add, free_record, and_self])).trans_eq
    (by rw [p.old_face])

lemma fare_clip (z : X.Label → C) (x s) :
    (p.Y.state.eval (clip X.bound s)).fare z x = (X.state.eval s).fare z x := by
  rw [p.Y_eq,p.old_cut.fare_clip p.late,p.old_face]

lemma continues_Y : X.Continues e p.Y where
  le g d := (p.Y.map g).entropy_clip_le X.bound d <|
    (X.fare_map g d).congr fun s => (p.fare_clip _ _ s).symm
  steps := by
    refine .single ⟨0,id,p.y,p.a,Function.surjective_id,rfl,
      by simpa using p.low_y, by simpa using p.low_a, fun s => ?_⟩
    rw [p.Y_eval, ← p.eval_side]
    exact ⟨by simpa using p.M_old s 0 0,p.holds_side s 0 0⟩

lemma Y_rate : p.Y.entropy e.val = p.rate (e.val,0) := by
  refine tendsto_nhds_unique (p.Y.fare _) ?_
  simp only [p.Y_eval]
  exact p.copy_y

lemma Y_free : (p.Y.map f).entropy v = 0 := by
  by_cases hv : v = 0
  · subst v; exact entropy_zero _
  refine tendsto_nhds_unique (p.Y.fare_map f _) ?_
  simp only [p.Y_eval]
  exact p.free_y hv

lemma fare_Z (z : X.Label → C) (x s) :
    (p.Z.state.eval s).fare z x = (p.Y.state.eval s).fare z (p.delta.eval s + x) := by
  simp only [Z,eval_shift,Coeff.eval_neg,Config.fare_shift,sub_neg_eq_add,add_comm]

lemma Z_le (g : B → C) (d) :
    (p.Z.map g).entropy d ≤ ((X.map f).map g).entropy d := by
  refine (p.Z.map g).entropy_clip_le X.bound d <|
    (X.fare_map (g ∘ f) d).congr fun s => ?_
  change _ = (p.Z.state.eval _).fare _ _
  rw [p.fare_Z,p.low_delta.clip_zero,zero_add,p.fare_clip]
  rfl

lemma Z_rate : p.Z.entropy e.val = p.rate (0,1) := by
  refine tendsto_nhds_unique (p.Z.fare _) ?_
  simp only [p.fare_Z,p.Y_eval]
  exact p.copy_z

lemma Z_free : p.Z.entropy (-v) = 0 := by
  by_cases hv : v = 0
  · subst v; simp
  refine tendsto_nhds_unique (p.Z.fare _) ?_
  simp only [p.fare_Z,p.Y_eval]
  exact p.free_z hv

/-! ## Aligning a delayed copy -/

def align (m : ℕ) (d : Coeff Base) : PState F X.Label :=
  p.trunk.delay m + {DynObs.record d X.sym}

lemma align_eval (m d s) :
    (p.align m d).eval s = p.M (drop m s) (d.eval s) 0 := by
  simp only [align,eval_add,eval_delay,eval_singleton,DynObs.eval_record,trunk_eval]

lemma align_z (m d s) :
    ((p.align m d).eval s).Holds ((p.delta.delay m).eval s).place (f ∘ X.sym) := by
  rw [align_eval,Coeff.eval_delay]
  exact p.holds_z_zero _ _

lemma align_old (m d s) :
    (X.state.eval (drop m s)).shift (-(p.z.delay m).eval s) ≤
      ((p.align m d).eval s).shift (-(p.delta.delay m).eval s) := by
  rw [align_eval,Coeff.eval_delay,Coeff.eval_delay]
  have e (t) : -p.z.eval t = -p.y.eval t + -p.delta.eval t := by
    rw [p.eval_delta]; abel
  rw [e,Config.shift_add]
  exact Multiset.map_le_map (p.M_old ..)

variable {m : ℕ} {d : Coeff Base} (h : d.Supp (Ici (m+p.bound)))
include h

lemma align_quote : (p.align m d).Quote (m+X.bound) X.sym X.rebate :=
  (p.trunk_quote.delay m).add (.record
    (h.mono (Ici_subset_Ici.mpr (Nat.add_le_add_left p.after.le _))) (.self _))

omit h in
lemma trunk_delayed : (p.trunk.delay m).Supp (Iio (m+p.bound)) :=
  p.trunk_supp.delay _ (fun _ hi => Nat.add_lt_add_left hi _)

lemma align_face :
    (p.align m d).face (m+p.bound) = p.Y.state.delay m := by
  rw [align,face_add,p.trunk_delayed.face]
  change _ + {DynObs.face _ _} = _
  have : Coeff.delay m (0 : Coeff Base) = 0 := Finsupp.embDomain_zero _
  simp only [DynObs.face_record_late _ h,Y,delay_add_state,delay_singleton,DynObs.delay_record,this]

lemma align_cut : (p.align m d).Cut (m+p.bound) X.sym where
  front := by
    rw [align,front_add]
    exact ⟨p.trunk_delayed.front, by simp [Front,DynObs.record,-Prod.forall]⟩
  holds s := by
    rw [p.align_face h,eval_delay]
    exact p.Y.holds _

lemma align_splice (s t) :
    (p.align m d).eval (splice (m+p.bound) s t) = p.M (drop m s) (d.eval t) 0 := by
  rw [align_eval,drop_splice,splice_right h.dep]
  exact splice_left (p.M_dep ..) _ _

lemma start_splice (s t) :
    (p.Y.send m d).eval (splice (m+p.bound) s t) = (p.M (drop m s) 0 0).shift (d.eval t) := by
  rw [p.Y.send_splice (b := m+p.bound) le_rfl h,p.Y_eval]

omit h in
/-- The right partner in an echo may be the isolated fork
with arbitrary fixed motions of the two ports; translate to
bring its Y record back. -/
lemma echo_M {S : PState F X.Label} {L : Scales → Config F X.Label}
    (hs : S.face (m+p.bound) = p.Y.state.delay m) (t) (a : Base) (b : ℝ)
    (j : ∀ s, Config.Join (L s) ((p.M (drop m s) a b).shift (-a))
      (S.eval (splice (m+p.bound) (s+s) t))) :
    S.Echo (m+p.bound) X.sym t L (p.rate (a,b)) := by
  refine ⟨_,fun _ => (p.holds_y _ a b).back,j,?_⟩
  simp only [price_shift,hs,eval_delay,p.Y_eval]
  exact p.rate_drop a b m

lemma swing : (p.align m d).Swing (p.Y.send m d) (m+p.bound) X.sym := by
  have s := p.Y.send_face (b := m+p.bound) le_rfl h
  refine ⟨p.align_cut h,p.Y.cut_send le_rfl h,(p.align_face h).trans s.symm,fun t => ?_⟩
  refine ⟨_,p.echo_M (p.align_face h) t (d.eval t) 0 (fun r => ?_),?_⟩
  · rw [p.align_splice h,p.start_splice h,drop_add]
    simpa using (p.M_join (drop m r) (drop m r) 0 0 (d.eval t) 0).shift
      (d.eval t) (-d.eval t)
  rw [← map_neg,Prod.neg_mk,neg_zero]
  refine p.echo_M s t _ _ fun r => ?_
  rw [p.align_splice h,p.start_splice h,drop_add]
  simpa using (p.M_join (drop m r) (drop m r) (d.eval t) 0 (-d.eval t) 0).shift 0 (d.eval t)

lemma earns : (p.align m d).Earns (m+p.bound) X.sym (f ∘ X.sym)
    (fun s => (p.delta.delay m).eval s + e.val) (p.rate (0,1)) := by
  intro t
  rw [← map_neg,Prod.neg_mk,neg_zero]
  refine ⟨(fun s => p.M (drop m s) (d.eval t) 1),
    p.echo_M (p.align_face h) t _ _ (fun s => ?_), fun s => ?_⟩
  · rw [p.align_splice h,drop_add]
    simpa using p.M_join (drop m s) (drop m s) (d.eval t) 1 0 (-1)
  dsimp only
  rw [p.align_splice h,Coeff.eval_delay,drop_splice,splice_left p.high_delta.dep]
  exact Config.After.record (p.pass_z ..)

end Fork
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
