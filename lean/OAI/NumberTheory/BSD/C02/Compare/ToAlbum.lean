module

public import OAI.NumberTheory.BSD.C02.Compare.Resonance
public import OAI.NumberTheory.BSD.C02.Compare.Song
public import OAI.NumberTheory.BSD.C02.Compare.Pattern
public import OAI.NumberTheory.BSD.C02.Compare.Path

/-!
# Comparison for an album, from a choir

We assume songs rendering the individual patterns and parks with
the right bill functions. The mixed list is priced with one header.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open Wisp Filter Topology
open scoped RankCircuits

variable {B : Bench} {I : Type 1} {D : Catalog Arena2}

namespace Song

variable {d : Rack D} {R : Run B} {v : B.V} {l : Gear}

/-- At equal fraction parameters. -/
def Fits (x : Song B d.slot) (J k : ℝ) (T : Trial R v l I) (u : Voucher T.cv d) : Prop :=
  Emits u (fun i => (x.tone J k k l v (T.time i)).air (T.cv.price i))

theorem Fits.valid {x : Song B d.slot} {J k} {T : Trial R v l I} {u : Voucher T.cv d}
    (h : x.Fits J k T u) (hJ : 0 < J) (hk : 0 < k) (near : u.tile.Near T.uf) :
    u.Valid (x.size + |mass d|) :=
  Emits.valid h near (.of_forall fun i => (x.motion hJ hk l v _ (T.cv.price i)).good k hk)

def Plays {P : Album B} (x : Song B d.slot) (R : Run B) (p : Pattern P d) : Prop :=
  Tendsto x.bill atTop (𝓝 p.fee) ∧
  ∀ {J k}, 0 < J → 0 < k → ∀ {v l I} (T : Trial R v l I),
    x.Fits J k T (p.voucher T J (k * J^5))

def Parks (x : Song B d.slot) (R : Run B) (p : Park d) : Prop :=
  x.bill = 0 ∧
  ∀ {J k}, 0 < J → 0 < k → ∀ {v l I} (T : Trial R v l I),
    x.Fits J k T (p.voucher T.cv)

variable {P : Album B}

theorem pattern_near (h : P.Valid R) (p : Pattern P d) (T : Trial R v l I)
    (J L : ℝ) (hL : 0 < L) :
    (p.voucher T J L).tile.Near T.uf := by
  -- Like SprayRoom.pair_near. Right centered.
  obtain ⟨_,perf⟩ := h p.plays
  refine ⟨1 + ‖wall (J * L)‖, ?_⟩
  filter_upwards [perf.left T hL 1 one_pos] with i hi
  simp only [Pattern.voucher, Trial.voucher, Stream.pairTile, Spray.field,
    Spray.offset, Spray.map, Format.supp_mul, Format.supp_map]
  rintro z (⟨a,ha,rfl⟩ | hz)
  · exact (norm_add_le ..).trans (add_le_add (hi _ ha) le_rfl)
  · simp only [Trial.reed, Reed.spray, Comb.spray, Spray.core] at hz
    obtain rfl : z = 0 := Format.supp_atom _ _ _ hz
    rw [norm_zero]
    positivity

theorem Plays.valid (h : P.Valid R)
    {x : Song B d.slot} {p : Pattern P d} (hx : x.Plays R p)
    (T : Trial R v l I) {J L} (hJ : 0 < J) (hL : 0 < L) :
    (p.voucher T J L).Valid (x.size + |mass d|) := by
  have hk : 0 < L/J^5 := by positivity
  have e := hx.2 hJ hk T
  rw [div_mul_cancel₀ _ (by positivity)] at e
  exact e.valid hJ hk (pattern_near h p T J L hL)

end Song

namespace Stock

variable (S : Stock B)

abbrev tr (l : Gear) (m : S.run.All) : Trial S.run m.1 l (Raw m.1) :=
  S.run.trial _ _ m.2

abbrev cv (l : Gear) (m : S.run.All) := (S.tr l m).cv

end Stock

namespace Mix

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

open Sum

@[implicit_reducible]
def head (r : L ⊕ M → Rack D) {a : ℝ} (ha : 0 < a) :
    Header (fun i => (r i).slot) where
  book := D
  rack := Rack.pi (r ∘ inl) * Rack.pi (r ∘ inr)
  get i u := (Equiv.sumPiEquivProdPi (fun i => r i)).symm u i
  pack := (Equiv.sumPiEquivProdPi (fun i => r i)).symm.bijective
  a := a
  pos := ha

variable (S : Stock B) {a J k : ℝ}

theorem phi (ha : 0 < a) (hJ : 0 < J) (hk : 0 < k) (l : Gear) (m : S.run.All)
    (r : L ⊕ M → Rack D) (x : ∀ i, Song B (r i).slot)
    (u : ∀ j, Voucher (S.cv l m) (r (inl j))) (v : ∀ j, Voucher (S.cv l m) (r (inr j)))
    (hu : ∀ j, (x (inl j)).Fits J k (S.tr l m) (u j))
    (hv : ∀ j, (x (inr j)).Fits J k (S.tr l m) (v j)) :
    ((Voucher.pi u).prod (Voucher.pi v)).phi a =
      (head r ha).listened x S J k k l m - (head r ha).tagFee := by
  refine Emits.phi (head r ha) (C := S.cv l m) (v := (Voucher.pi u).prod (Voucher.pi v))
    (z := (head r ha).listened x S J k k l m)
    (x := fun i j => (x j).tone J k k l m.1 i.1)
    ?_ (b := fun j => (x j).size) ?_ ((head r ha).tends_listened x S hJ hk hk l m)
  · unfold Song.Fits at hu hv
    refine ((Emits.pi hu).prod (Emits.pi hv)).congr (.of_forall fun i => ?_)
    simp only [bundle, Fintype.prod_sum_type, pull_prod, pull_pull]
    rfl
  · exact .of_forall fun i j =>
      ((x j).motion hJ hk l m.1 _ ((S.cv l m).price i)).good k hk

end Mix

namespace Choir

variable {S : Stock B} (Q : Choir S)

open Angle (kappa kappa_pos)
open Sum

def Offers (J : ℝ) (l₁ l₂ : Gear) (m : S.run.All) {d : Rack D}
    (u : Voucher (S.cv l₁ m) d) (v : ∀ n, Voucher (S.cv l₂ n) d) (fee : ℝ) : Prop :=
  ∃ x : Song B d.slot, Q.sings x ∧
    x.Fits J 1 (S.tr l₁ m) u ∧
    (∀ n, x.Fits J (kappa J) (S.tr l₂ n) (v n)) ∧
    x.due J l₂ = fee

theorem mix {a J} (ha : 0 < a) (hJ : 2 ≤ J) (l₁ l₂ : Gear) (m : S.run.All)
    {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (r : L ⊕ M → Rack D)
    (u : ∀ j, Voucher (S.cv l₁ m) (r (inl j)))
    (u' : ∀ j n, Voucher (S.cv l₂ n) (r (inl j)))
    (v : ∀ j, Voucher (S.cv l₁ m) (r (inr j)))
    (v' : ∀ j n, Voucher (S.cv l₂ n) (r (inr j)))
    (fee : L → ℝ)
    (hu : ∀ j, Q.Offers J l₁ l₂ m (u j) (u' j) (fee j))
    (hv : ∀ j, Q.Offers J l₁ l₂ m (v j) (v' j) 0) :
    ((Voucher.pi u).prod (Voucher.pi v)).phi a ≤
      S.run.allMean.avg (fun n =>
        ((Voucher.pi fun j => u' j n).prod (Voucher.pi fun j => v' j n)).phi a) + ∑ j, fee j := by
  have hp : 0 < J := by linarith only [hJ]
  choose x sx tx tx' fx using hu
  choose y sy ty ty' fy using hv
  let z (i : L ⊕ M) : Song B (r i).slot := Sum.rec x y i
  have sing (i) : Q.sings (z i) := by cases i with
    | inl j => exact sx j
    | inr j => exact sy j
  rw [Mix.phi S ha hp one_pos l₁ m r z u v tx ty]
  have eq := fun n => Mix.phi S ha hp (kappa_pos hp) l₂ n r z
    (fun j => u' j n) (fun j => v' j n) (fun j => tx' j n) (fun j => ty' j n)
  rw [funext eq, S.run.allMean.sub, S.run.allMean.const, sub_add_eq_add_sub]
  have e : ∑ i, (z i).due J l₂ = ∑ j, fee j := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun j _ => fx j)) (Finset.sum_eq_zero (fun j _ => fy j))).trans
      (add_zero _)
  rw [← e]
  exact sub_le_sub (Q.compare hJ l₁ l₂ m _ z sing) le_rfl


def Ask (J : ℝ) (l₁ l₂ : Gear) (m : S.run.All) {d : Rack D}
    (u : Voucher (S.cv l₁ m) d) (vp : ∀ n, Voucher (S.cv l₂ n) d)
    (c : ℝ) : Prop :=
  (∃ b, u.Valid b ∧ ∀ n, (vp n).Valid b) ∧ Q.Offers J l₁ l₂ m u vp c

theorem pattern_ask {P : Album B} (valid : P.Valid S.run)
    {J : ℝ} (hp : 0 < J) (l₁ l₂ : Gear) (m : S.run.All) {d : Rack D}
    (p : Pattern P d) (x : Song B d.slot) (sing : Q.sings x) (plays : x.Plays S.run p) :
    Q.Ask J l₁ l₂ m (p.voucher (S.tr l₁ m) J (J^5))
      (fun n => p.voucher (S.tr l₂ n) J (J^3/128))
      (x.due J l₂) := by
  have hk := kappa_pos hp
  rw [← one_mul (J ^ 5)]
  have ek : J^3 / 128 = kappa J * J^5 := by
    unfold kappa Angle.eps; field_simp; ring
  rw [ek]
  exact ⟨⟨_, plays.valid valid (S.tr l₁ m) hp (show 0 < 1 * J^5 by positivity),
      fun n => plays.valid valid (S.tr l₂ n) hp (show 0 < kappa J * J^5 by positivity)⟩,
    x, sing, plays.2 hp one_pos (S.tr l₁ m),
    fun n => plays.2 hp hk (S.tr l₂ n), rfl⟩

theorem album (P : Album B) (valid : P.Valid S.run)
    (pat : ∀ {D : Catalog Arena2} {d : Rack D} (p : Pattern P d),
      ∃ x : Song B d.slot, Q.sings x ∧ x.Plays S.run p)
    (park : ∀ {D : Catalog Arena2} {d : Rack D} (p : Park d),
      ∃ x : Song B d.slot, Q.sings x ∧ x.Parks S.run p) :
    Nonempty (P.Comp S.run) := by
  let x {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) := (pat p).choose
  have sing {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) : Q.sings (x p) :=
    (pat p).choose_spec.1
  have plays {D : Catalog Arena2} {d : Rack D} (p : Pattern P d) : (x p).Plays S.run p :=
    (pat p).choose_spec.2
  refine ⟨{
    bill := fun p => (x p).bill
    bill_lim := fun p => (plays p).1
    valid := fun {D d} p => ⟨(x p).size + |mass d|, by
      intro v l I T J L hJ hL
      exact (plays p).valid valid T hJ hL⟩
    edge := ?_
  }⟩
  intro D a J ha hJ l₁ l₂ v s
  let m : S.run.All := ⟨v,s⟩
  have hp : 0 < J := by linarith only [hJ]
  have hk := kappa_pos hp
  refine ⟨⟨(fun u => Q.Ask J l₁ l₂ m u), fun h => h.1, ?_⟩, ?_⟩
  · intro L M _ _ _ _ d e u u' fee h xs
    refine Q.mix ha hJ l₁ l₂ m (Sum.elim d e) u u'
      (fun j => (xs j).voucher _) (fun j _ => (xs j).voucher _) fee
      (fun j => (h j).2) (fun j => ?_)
    obtain ⟨y,sy,b,hy⟩ := park (xs j)
    exact ⟨y,sy, hy hp one_pos (S.tr l₁ m), fun n => hy hp hk (S.tr l₂ n),
      by simp [Song.due, b]⟩
  · intro d p
    exact Q.pattern_ask valid hp l₁ l₂ m p (x p) (sing p) (plays p)

end Choir
end OAI.NumberTheory.BSD.C02.Rehearsal
