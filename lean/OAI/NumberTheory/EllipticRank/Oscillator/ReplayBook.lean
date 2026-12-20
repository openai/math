module
public import OAI.NumberTheory.EllipticRank.Desk.Concert
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj}
variable {p : Concert}

/-- Data for normalized dimension/leak preserving transfer. -/
structure Replay (b : p.Book V) (W : C.Obj) where
  v : V.dim = V.volumeUnit
  w : W.dim = W.volumeUnit
  cut : Temp p.I → Lane p.I lanes → ℝˢ → W.Sub
  legal : Legal cut
  dim (t l a) :
    W.volumeUnit⁻¹ * (cut t l a).dim = V.volumeUnit⁻¹ * ((b.flag t l).cut a).dim
  leak (t l a u k d) :
    W.volumeUnit⁻¹ * (cut t l a).leak (cut u k d) =
    V.volumeUnit⁻¹ * ((b.flag t l).cut a).leak ((b.flag u k).cut d)

namespace Replay

attribute [legal] legal

variable {b : p.Book V} (r : Replay b W)
variable {t : Temp p.I} {l : Lane p.I lanes} {a : ℝˢ}

theorem top (h : (b.flag t l).cut a = ⊤) : r.cut t l a = ⊤ := by
  have e := r.dim t l a
  rw [h,Sub.dim_top,r.v,inv_mul_cancel₀ V.volumeUnit_pos.ne'] at e
  refine Sub.eq_of_le_of_dim_ge le_top ?_
  rw [Sub.dim_top,r.w]
  apply le_of_eq
  apply mul_left_cancel₀ (inv_ne_zero W.volumeUnit_pos.ne')
  rw [e,inv_mul_cancel₀ W.volumeUnit_pos.ne']

theorem bot (h : (b.flag t l).cut a = ⊥) : r.cut t l a = ⊥ := by
  have e := r.dim t l a
  rw [h,Sub.dim_bot,mul_zero,mul_eq_zero] at e
  symm
  exact Sub.eq_of_le_of_dim_ge bot_le (by rw [e.resolve_left (inv_ne_zero W.volumeUnit_pos.ne'), Sub.dim_bot])

theorem grain {s} (h : (b.flag t l).On s) : Grained (r.cut t l) s where
  le {a d} i := by
    have e := r.leak t l a t l d
    rw [Sub.leak_eq_zero.mpr (h.le i), mul_zero, mul_eq_zero] at e
    exact Sub.leak_eq_zero.mp (e.resolve_left (inv_ne_zero W.volumeUnit_pos.ne'))
  full i := r.top (h.full i)
  empty i := r.bot (h.empty i)

def flag (t : Temp p.I) (l : Lane p.I lanes) : W.Flag where
  cut := r.cut t l
  legal := by legal
  support := let ⟨_,g⟩ := (b.flag t l).support; ⟨_,r.grain g⟩

@[legal] theorem legal_flag : Legal r.flag := by
  legal_intro I t ht l hl
  obtain ⟨s,_,g⟩ := Flag.grains (x := fun i => b.flag (t i) (l i)) (by legal)
  apply Flag.plot_of s (fun i => r.grain (g i))
  change Plot (fun i => r.cut (t i) (l i))
  legal

theorem nowe (t l u k x) :
    (r.flag t l).nowe (r.flag u k) x = (b.flag t l).nowe (b.flag u k) x := by
  rw [Flag.nowe_eq,Flag.nowe_eq, div_eq_inv_mul, div_eq_inv_mul,
    Flag.owe_eq_val, Flag.owe_eq_val]
  layer a
  rw [Flag.cut_shift,Flag.cut_shift]
  exact r.leak ..

theorem ntail (t l u k a) :
    (r.flag t l).ntail (r.flag u k) a = (b.flag t l).ntail (b.flag u k) a :=
  le_antisymm
    (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ fun x _ => (r.nowe _ _ _ _ x).le)
    (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ fun x _ => (r.nowe _ _ _ _ x).ge)

theorem nd (t l u k) :
    (r.flag t l).nd (r.flag u k) = (b.flag t l).nd (b.flag u k) :=
  le_antisymm
    (Arena.Pt.d_le_of_owe_le _ _ _ _ (fun x _ => (r.nowe _ _ _ _ x).le)
      (fun x _ => (r.nowe _ _ _ _ x).le))
    (Arena.Pt.d_le_of_owe_le _ _ _ _ (fun x _ => (r.nowe _ _ _ _ x).ge)
      (fun x _ => (r.nowe _ _ _ _ x).ge))

variable [Testable (Lane p.I lanes)]

theorem distance (t u) (k : HPerm (Lane p.I lanes)) :
    (ravg fun l => ((r.flag t (k l)).d (r.flag u l))^2) / W.dim =
    (ravg fun l => ((b.flag t (k l)).d (b.flag u l))^2) / V.dim := by
  rw [r.w,r.v,div_eq_inv_mul,div_eq_inv_mul,
    ← ravg_mul _ (by legal), ← ravg_mul _ (by legal)]
  refine congrArg _ (funext fun l => ?_)
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← Flag.nd_sq, ← Flag.nd_sq,r.nd]

theorem tail (t u a) :
    (ravg fun l => ((r.flag t l).tail (r.flag u l) a)^2) / W.dim =
    (ravg fun l => ((b.flag t l).tail (b.flag u l) a)^2) / V.dim := by
  rw [r.w,r.v,div_eq_inv_mul,div_eq_inv_mul,
    ← ravg_mul _ (by legal), ← ravg_mul _ (by legal)]
  refine congrArg _ (funext fun l => ?_)
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← Flag.ntail_sq, ← Flag.ntail_sq,r.ntail]

/-- Transfer of book (the normalized flag geometry replays). -/
def book : p.Book W where
  flag := r.flag
  legal := r.legal_flag
  zero l := by
    exact HX.Obj.Flag.ext fun a => by
      rw [Flag.cut_zero]
      split
      · exact r.top (by rw [b.zero,Flag.cut_zero,ite_eq_left ‹_›])
      · exact r.bot (by rw [b.zero,Flag.cut_zero,ite_eq_right ‹_›])
  box t l := ⟨fun i => r.top ((b.box t l).low i),fun i => r.bot ((b.box t l).high i)⟩
  law mv mw ma := by rw [r.tail]; exact b.law mv mw ma
  cov mv g := by rw [r.distance]; exact b.cov mv g
  keep_pos s g w k := by rw [r.distance]; exact b.keep_pos s g w k
  keep_neg s g w k := by rw [r.distance]; exact b.keep_neg s g w k

end Replay
end OAI.NumberTheory.RankCircuits.XTR
