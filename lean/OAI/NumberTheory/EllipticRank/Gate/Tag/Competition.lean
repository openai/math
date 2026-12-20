module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Pool
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Room
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Preserve
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Ramp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems

namespace Theater.Item
variable {t : Theater} (A : t.Item) (r : Shard)

/-- Tagged candidate, with tracked width loss. -/
structure Entry where
  x : Pile t r (t.Pair r)
  b : ℝ
  nn : 0 ≤ b
  le : b ≤ 1
  tag (i l) : Costume t.frame (t.site i.2 (t.stock.color l)) A.sku
     (t.room b i.2) (t.tagTrim i.2) x.packet.desk.2
    (t.lineLift r i l ∘ x.packet.signal)

namespace Entry
variable {A r} (p : A.Entry r)

lemma tuned : t.Tuned r A p.x.packet :=
  ⟨p.x.tone, fun i l => ((p.tag i l).mono (t.room_end p.le _) (t.tagTrim_end _)).fit⟩

abbrev launch {x} (h : A.Starts (r := r) x) : A.Entry r where
  x := x
  b := 0
  nn := le_rfl
  le := zero_le_one
  tag i l := (h.tag i l).mono (t.room_start _) (t.tagTrim_start _)

abbrev copy [WAPI] {s} (C : t.Rolling) (u : Shard.Lift r s) : A.Entry s where
  x := p.x.copy u
  b := p.b
  nn := p.nn
  le := p.le
  tag i l := by
    let j := u.rep t.toStage i
    have c := together_carry (fun _ : u.I => p.x.packet) C.traffic j.1
    exact (p.tag j.2 l).carry _ c

/-- Minimize mask deficits plus width knob and a slight preference
for high rate. -/
def loss :=
  max 0 (p.x.ht - A.h) + max 0 (A.e - p.x.e) + p.b + t.eps*max 0 (t.N - p.x.e)

lemma pays :
    0 ≤ p.loss ∧ p.b ≤ p.loss ∧ p.x.ht - A.h ≤ p.loss ∧ A.e - p.x.e ≤ p.loss := by
  have h := mul_nonneg t.eps_pos.le (le_max_left 0 (t.N - p.x.e))
  have h' := p.nn
  unfold loss
  have a := le_max_left 0 (p.x.ht - A.h)
  have b := le_max_left 0 (A.e - p.x.e)
  have c := le_max_right 0 (p.x.ht - A.h)
  have d := le_max_right 0 (A.e - p.x.e)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Near optimum through all shard sets. -/
def Top : Prop := ∀ {s} (q : A.Entry s), p.loss ≤ q.loss + t.eps^16

lemma copy_top [WAPI] (h : p.Top) (C : t.Rolling) {s} (u : Shard.Lift r s) :
    (p.copy C u).Top := by
  intro _ q
  apply le_trans _ (h q)
  unfold loss copy
  dsimp
  rw [p.x.copy_e]
  gcongr
  exact p.x.copy_ht u

lemma bound (h : p.Top) (_C : t.Rolling) (hA : A.Initial) :
    p.loss ≤ (t.N : ℝ)⁻¹ := by
  obtain ⟨s,x,m⟩ := hA
  apply (h (launch m)).trans
  have z : (0:ℝ) ≤ (t.N : ℝ)⁻¹ / 4 := by positivity
  have l := max_le z (sub_le_iff_le_add'.mpr m.cost)
  have k := max_le z (sub_le_iff_le_add'.mpr m.rate)
  have a : t.eps*max 0 (t.N - x.e) ≤ (t.N : ℝ)⁻¹ / 4 := by
    have h : max 0 (t.N - x.e) ≤ (t.N:ℝ) := max_le (by positivity) (sub_le_self _ x.e_nn)
    gpay both t [h,le_max_left 0 (t.N - x.e)]
  have b : t.eps^16 ≤ (t.N : ℝ)⁻¹ / 4 := by gpay both t
  unfold loss launch
  dsimp
  linarith only [l,k,a,b]

lemma step (h : p.Top) (C : t.Rolling) (hA : A.Initial) : p.b + t.eps^16 ≤ 1 := by
  apply (add_le_add_left (p.pays.2.1.trans (p.bound h C hA)) _).trans
  gpay both t

end Entry

lemma winner (hA : A.Initial) : ∃ (r : Shard) (p : A.Entry r), p.Top := by
  let S := {z : ℝ | ∃ (r : Shard) (p : A.Entry r), p.loss = z}
  have l : BddBelow S := by
    exact ⟨0, by rintro _ ⟨_,p,rfl⟩; exact p.pays.1⟩
  obtain ⟨r,x,m⟩ := hA
  have e : S.Nonempty := ⟨_,r,Entry.launch m,rfl⟩
  obtain ⟨_,⟨s,p,rfl⟩,h⟩ :=
    exists_lt_of_csInf_lt e (lt_add_of_pos_right (sInf S) (pow_pos t.eps_pos 16))
  exact ⟨s,p,fun q => h.le.trans (add_le_add_left (csInf_le l ⟨_,q,rfl⟩) _)⟩

/-- Rate protected against single knob step. -/
lemma Entry.protect {A : t.Item} {r s} (p : A.Entry r)
    (h : p.Top) (C : t.Rolling)
    (q : A.Entry s) (cheaper : q.x.ht ≤ p.x.ht)
    (step : q.b ≤ p.b + t.eps^16) :
    q.x.e ≤ p.x.e + t.eps^8 := by
  by_contra! n
  have v : p.x.e ≤ q.x.e := (le_add_of_nonneg_right (by positivity)).trans n.le
  have cap : q.x.e ≤ t.N := (C.cap q.x).trans ((t.vol_pair s).trans (by gpay t))
  have i := h q
  unfold Entry.loss at i
  rw [max_eq_right (sub_nonneg.mpr (v.trans cap)),max_eq_right (sub_nonneg.mpr cap)] at i
  have a := max_le_max (le_refl (0:ℝ)) (sub_le_sub cheaper (le_refl A.h))
  have b := max_le_max (le_refl (0:ℝ)) (sub_le_sub (le_refl A.e) v)
  have c : 2*t.eps^16 ≤ t.eps*t.eps^8 := by gpay both t
  linarith only [mul_lt_mul_of_pos_left n t.eps_pos,i,a,b,c,step]
